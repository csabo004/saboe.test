#!/usr/bin/env python3
"""Fills the News tab. Runs once each morning on GitHub.

What it does, in order:
  1. Reads the official feeds listed in sources.json, and nothing else.
  2. Keeps the stories that match the topics below.
  3. Saves them as news/YYYY-MM-DD/stories.json, one folder per day.
  4. Deletes day folders older than six months.
  5. Rewrites news/index.json, the list of days that the tab reads.

Rules it keeps:
  - It writes inside the news folder only. It never touches index.html, CNAME or the pictures.
  - It uses only what comes with Python, no password and no AI. The synopsis is the source's own.
  - Everything in a feed is treated as plain text. Links must be https and on the source's own domain.
  - One broken feed never stops the others. If every feed fails, nothing changes.

Try it on a computer:   python3 update_news.py --site FOLDER --check     (reads feeds, writes nothing)
"""
import argparse, calendar, gzip, io, json, os, re, sys, time, unicodedata
import urllib.error, urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import parse_qsl, urlencode, urlsplit, urlunsplit
from zoneinfo import ZoneInfo

HERE = Path(__file__).resolve().parent
EASTERN = ZoneInfo("America/New_York")
KEEP_MONTHS = 6          # day folders older than this are deleted
NEWEST_DAYS = 4          # a story older than this is not news any more
FIRST_RUN_DAYS = 14      # the very first morning looks back a little further
SYNOPSIS_LENGTH = 320    # characters, cut at the end of a sentence where possible
MAX_FEED_BYTES = 8_000_000
REST = 5                 # seconds between two feeds on the same site
DAY_NAME = re.compile(r"\d{4}-\d{2}-\d{2}")

# ---------------------------------------------------------------- topics
# Written as patterns. \b is the edge of a word, so "ai" never matches "aircraft".
def words(*patterns): return re.compile("|".join(patterns), re.I)

UNMANNED = r"\b(?:un(?:manned|crewed)|autonomous|robotic|remotely operated|drone)"
TOPICS = [
    ("Counter-drone", words(
        r"\bc-?s?uas\b", r"\b(?:counter|anti)[- ]?(?:drones?|s?uas|uavs?|un(?:manned|crewed))\b",
        r"\bdrone (?:defen[cs]e|threat|incursion|detection|interceptor)s?\b",
        r"\b(?:counter(?:s|ing)?|defeat(?:s|ing)?|down(?:s|ed|ing)?|detect(?:s|ing)?|intercept(?:s|ed|ing)?|against|hostile|enemy)\b[^.]{0,40}\bdrones?\b",
        r"\bjiatf[- ]?401\b")),
    ("Maritime drones", words(
        UNMANNED + r"[- ](?:surface|underwater|undersea|maritime|sea|sail|marine)\b",
        UNMANNED + r"[- ](?:[a-z]+ )?(?:boats?|ships?|vessels?|submarines?|sailboats?)\b",
        r"\b(?:surface|underwater|undersea|sea|sail|naval|maritime) ?drones?\b", r"\bsaildrones?\b",
        r"\b[mls]?usvs?\b", r"\b(?:xl)?uuvs?\b", r"\bunderwater glider")),
    ("Drones", words(
        r"\bdrones?\b", r"\bs?uas\b", r"\buavs?\b", r"\bsuas\b", r"\bfpv\b", r"\bquad(?:copter|rotor)s?\b", r"\bmq-\d+\w?\b",
        r"\bun(?:manned|crewed) (?:aerial|aircraft|air|systems?)\b", r"\bcollaborative combat aircraft\b", r"\bloitering munitions?\b")),
    ("3D printing", words(
        r"\b3-?d[- ]print\w*", r"\bthree-dimensional(?:ly)? print\w*", r"\badditive(?:ly)?[- ]manufactur\w*", r"\badvanced manufacturing\b")),
    ("Technology", words(
        r"\bartificial intelligence\b", r"\bmachine learning\b", r"\bautonom(?:y|ous)\b", r"\brobot\w*", r"\bquantum\b", r"\bhypersonic\w*",
        r"\bdirected[- ]energy\b", r"\blasers?\b", r"\bsemiconductors?\b", r"\bmicroelectronics\b", r"\bemerging tech\w*",
        r"\bprototyp\w+", r"\bnew technolog\w+", r"\badvanced technolog\w+", r"\binnovati(?:on|ve)\b", r"\bbiotech\w*", r"\bsatellites?\b",
        r"\bnext-gen(?:eration)?\b", r"\bexoskeletons?\b", r"(?-i:\bAI\b)")),
    ("Data and analytics", words(
        r"\banalytics?\b", r"\bdata[- ](?:analysis|science|scientists?|driven|centric|cent(?:er|re)s?|platforms?|sharing|fusion|sets?)\b",
        r"\bdatasets?\b", r"\bbig data\b", r"\bgeospatial\b", r"\bdigital twins?\b", r"\b(?:sensor|satellite|mission|operational) data\b")),
]
MONEY = words(r"\binvest(?:s|ed|ing|ments?)?\b", r"\bcontracts?\b", r"\bprocure\w*", r"\bfunding\b", r"\bto (?:buy|acquire)\b", r"\bidiq\b",
              r"\$ ?[\d.,]+ ?(?:million|billion|[mb])\b", r"£ ?[\d.,]+ ?(?:million|billion|[mb]n?)\b")
# Money on its own could be about housing or a golf course. It counts when the story is also about equipment or security.
MONEY_NEEDS = words(r"\bweapons?\b", r"\bdefen[cs]e\b", r"\bcapabilit(?:y|ies)\b", r"\bmissiles?\b", r"\bmunitions?\b", r"\baircraft\b",
                    r"\bship(?:building|yards?)\b", r"\bfleet\b", r"\bradars?\b", r"\bsensors?\b", r"\bsecurity\b", r"\bindustrial base\b",
                    r"\bcutters?\b", r"\bsubmarines?\b", r"\bsatellites?\b", r"\btechnolog\w+")
# These count anywhere in a story.
SECURITY = [r"\bcyber(?!\w*(?:bully|monday))\w*", r"\bcritical (?:infrastructure|minerals)\b", r"\b(?:port|maritime|arctic|space) security\b", r"\bmissile defen[cs]e\b",
    r"\bgolden dome\b", r"\bballistic missiles?\b", r"\bnorad\b", r"\bforeign (?:adversar|interference|intelligence)\w*", r"\bcounter-?intelligence\b", r"\bespionage\b",
    r"\bpost-quantum\b", r"\bthreats? (?:assessment|to (?:the |our |national )*security)\b", r"\bexploit\w* (?:of |a |an |the )*(?:\w+ )?vulnerabilit(?:y|ies)\b",
    r"\bdefen[cs]e (?:strategy|secrets|industrial strategy)\b", r"\bnational defen[cs]e strategy\b"]
# These are common in passing, so they count in a headline only.
SECURITY_HEADLINE = words(*SECURITY, r"\bnational security\b(?! advis[eo]r)", r"\bhomeland (?:security(?! task force| investigations)|defen[cs]e)\b", r"\bglobal security\b",
    r"\bdeterrence\b", r"\bsecurity council\b", r"\bdisarmament\b", r"\bnuclear (?:weapons?|deterren\w+|non-?proliferation)\b", r"\bsanctions?\b", r"\bceasefire\b", r"\bterrorism\b")
SECURITY = words(*SECURITY)
# A court case is crime news. It stays only when it is about drones, technology, data or cyber.
COURT = words(r"\b(?:sentenced|convicted|pleads?|pleaded|guilty|indicted|charged|charges|arrested|extradited|prison|fugitives?|removal court|deport)\b")
NEVER = words(r"^daily press briefing\b", r"^biographical notes\b")
TOPIC_NAMES = ["Drones", "Counter-drone", "Maritime drones", "3D printing", "Technology", "Data and analytics", "Investments", "National security"]
WEIGHT = {"Counter-drone": 6, "Maritime drones": 6, "Drones": 5, "3D printing": 5, "Data and analytics": 3, "Technology": 3, "National security": 2, "Investments": 1}

def topics_of(title, synopsis, always=None):
    """Returns the topics a story matches and a score. A match in the headline counts double."""
    both, found, score = f"{title}. {synopsis}", [], 0
    if NEVER.search(title): return [], 0
    def add(name, pattern):
        nonlocal score
        if pattern.search(both):
            found.append(name); score += WEIGHT[name] * (2 if pattern.search(title) else 1)
    for name, pattern in TOPICS: add(name, pattern)
    if "Drones" not in found and "Counter-drone" in found and re.search(r"drone|uas|uav|unmanned|uncrewed", both, re.I): found.append("Drones")
    if always and always not in found: found.append(always); score += WEIGHT[always]
    if COURT.search(title) and not found and not re.search(r"\bcyber", both, re.I): return [], 0
    if SECURITY_HEADLINE.search(title): found.append("National security"); score += WEIGHT["National security"] * 2
    else: add("National security", SECURITY)
    if found and MONEY.search(both) or MONEY.search(title) and MONEY_NEEDS.search(both): found.append("Investments"); score += WEIGHT["Investments"]
    return [t for t in TOPIC_NAMES if t in found], score

BRANCHES = [("Coast Guard", r"\b(?:coast guard|uscgc?)\b"), ("Marine Corps", r"\b(?:marine corps|u\.?s\.? marines?|marines)\b"),
            ("Space Force", r"\b(?:space force|guardians|space (?:delta|systems command))\b"),
            ("Air Force", r"\b(?:air force|airm[ae]n|afb|air wing|fighter wing|air national guard)\b"),
            ("Navy", r"\b(?:navy|naval|sailors?|uss|seabees?)\b"), ("Army", r"\b(?:army|soldiers?|infantry|fort [A-Z]\w+)\b")]
def branch_of(title, synopsis):
    """The general military feed covers every branch, so sort its stories by the branch they name first."""
    for text in (title, synopsis):
        hits = [(m.start(), name) for name, p in BRANCHES if (m := re.search(p, text, re.I))]
        if hits: return min(hits)[1]
    return None

# ---------------------------------------------------------------- cleaning
class _Text(HTMLParser):
    SKIP, BREAK = {"script", "style", "noscript", "template", "svg", "iframe"}, {"p", "br", "div", "li", "h1", "h2", "h3", "h4", "tr"}
    def __init__(self): super().__init__(convert_charrefs=True); self.out, self.deep = [], 0
    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP: self.deep += 1
        elif tag in self.BREAK: self.out.append(" ")
    def handle_endtag(self, tag):
        if tag in self.SKIP: self.deep = max(0, self.deep - 1)
        elif tag in self.BREAK: self.out.append(" ")
    def handle_data(self, data):
        if not self.deep: self.out.append(data)

def plain(value, limit=4000):
    """Turns whatever a feed holds into one line of plain text."""
    value = (value or "")[:200_000]
    for _ in range(2):                      # some feeds escape their HTML twice
        if "<" in value or "&" in value:
            reader = _Text(); reader.feed(value); reader.close(); value = "".join(reader.out)
    # Drop control characters and the invisible ones that can reverse or hide text.
    value = "".join(" " if c in "\n\r\t\u2028\u2029" else c for c in value if c in "\n\r\t\u2028\u2029" or unicodedata.category(c) not in ("Cc", "Cf", "Co", "Cs", "Cn"))
    return re.sub(r"\s+", " ", value).strip()[:limit]

def shorten(text, length=SYNOPSIS_LENGTH):
    if len(text) <= length: return text
    cut = text[:length + 1]
    ends = [m.end() for m in re.finditer(r"(?<![A-Z])(?<!\b[A-Z][a-z])(?<!\bSgt)(?<!\bCmdr)(?<!\bCapt)(?<!\bMaj)(?<!\bGen)(?<!\bAdm)(?<!\bInc)[.!?][\"”’)]?(?= )", cut)]
    if ends and ends[-1] >= 90: return cut[:ends[-1]]
    return cut[:cut.rfind(" ")].rstrip(" ,;:-") + "…"

def synopsis_of(raw, title):
    text = plain(raw)
    text = re.sub(r"\s*The post .{0,300}? (?:appeared first on|first appeared on) .*$", "", text)
    text = re.sub(r"\s*(?:\[(?:…|\.\.\.)\]|(?:Read|Continue reading|Learn) more.{0,20})$", "", text).strip()
    if len(text) < 25 or text.casefold().rstrip(".") == title.casefold().rstrip("."): return ""
    return shorten(text)

TRACKING = re.compile(r"^(?:utm_|fbclid$|gclid$|mc_|ref$|source$|tmstv$)", re.I)
def safe_link(link, domains):
    """Returns a clean https address on one of the source's own domains, or None."""
    link = (link or "").strip()
    if not link or len(link) > 600 or re.search(r"[\s<>\"'`\\\x00-\x1f\x7f-\uffff]", link): return None
    try:
        parts = urlsplit(link); port = parts.port
    except ValueError: return None
    host = (parts.hostname or "").lower()
    if parts.scheme.lower() != "https" or parts.username or parts.password or port not in (None, 443): return None
    if not any(host == d or host.endswith("." + d) for d in domains): return None
    query = urlencode([(k, v) for k, v in parse_qsl(parts.query, keep_blank_values=True) if not TRACKING.search(k)])
    return urlunsplit(("https", host, parts.path or "/", query, ""))

def when(text):
    """Reads a feed's date, whichever of the two usual forms it has, as UTC."""
    text = (text or "").strip()
    if not text: return None
    try: moment = datetime.fromisoformat(text.replace("Z", "+00:00"))
    except ValueError:
        try: moment = parsedate_to_datetime(text)
        except (TypeError, ValueError, IndexError): return None
    if moment.tzinfo is None: moment = moment.replace(tzinfo=timezone.utc)
    try: return moment.astimezone(timezone.utc)
    except (OverflowError, ValueError): return None

# ---------------------------------------------------------------- reading feeds
class _SameSite(urllib.request.HTTPRedirectHandler):
    """Follows a redirect only to https on the same organization's domain."""
    def __init__(self, domains): self.domains = domains
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not safe_link(newurl.split("#")[0], self.domains): raise ValueError("sent us to another site")
        return super().redirect_request(req, fp, code, msg, headers, newurl)

def fetch(source):
    home = ".".join(urlsplit(source["feed"]).hostname.split(".")[-2:])
    request = urllib.request.Request(source["feed"], headers={
        "User-Agent": "daily-news-tab/1.0 (personal website feed reader; one visit each morning)",
        "Accept": "application/rss+xml, application/atom+xml, application/xml;q=0.9, text/xml;q=0.9, */*;q=0.1"})
    with urllib.request.build_opener(_SameSite([home, *source["links"]])).open(request, timeout=30) as reply:
        body = reply.read(MAX_FEED_BYTES + 1)
    if body[:2] == b"\x1f\x8b":              # packed to travel lighter: unpack, with the same size limit
        body = gzip.GzipFile(fileobj=io.BytesIO(body)).read(MAX_FEED_BYTES + 1)
    if len(body) > MAX_FEED_BYTES: raise ValueError("the feed is too large")
    return body

def parse(body):
    """Reads RSS or Atom into plain dictionaries. Raises ValueError if it is neither."""
    if b"<!ENTITY" in body[:20_000].upper(): raise ValueError("the feed holds something a feed shouldn't")
    try: root = ET.fromstring(body.strip())
    except ET.ParseError as problem: raise ValueError(f"the feed is not readable ({problem})") from None
    name = lambda e: e.tag.rsplit("}", 1)[-1].lower() if isinstance(e.tag, str) else ""
    if name(root) not in ("rss", "rdf", "feed"): raise ValueError("the page is not a feed")
    stories = []
    for item in root.iter():
        if name(item) not in ("item", "entry"): continue
        got = {}
        for child in item:
            key = name(child)
            if key == "link" and child.get("href"):
                if child.get("rel", "alternate") == "alternate": got.setdefault("link", child.get("href"))
            elif key in ("title", "link", "description", "summary", "encoded", "content", "guid", "pubdate", "published", "updated", "date"):
                got.setdefault(key, "".join(child.itertext()))
        stories.append({"title": got.get("title"), "link": (got.get("link") or "").strip() or got.get("guid"),   # some feeds put the address in guid
                        "text": got.get("description") or got.get("summary") or got.get("content") or "",
                        "date": got.get("pubdate") or got.get("published") or got.get("date") or got.get("updated")})
    return stories

def read_source(source, getter):
    """Returns (stories, problem). Never raises, so one bad feed can't stop the rest."""
    try: items = parse(getter(source))
    except urllib.error.HTTPError as e: return None, f"the site answered {e.code}"
    except (urllib.error.URLError, TimeoutError, OSError) as e: return None, f"no answer ({type(e).__name__})"
    except Exception as e: return None, str(e)[:120] or type(e).__name__
    kept, odd = [], None
    for item in items:
        try:
            title, link, moment = shorten(plain(item["title"]), 180), safe_link(item["link"], source["links"]), when(item["date"])
            if not title or not link or not moment:
                odd = odd or f"skipped a story with link {str(item['link'])[:80]!r} and date {str(item['date'])[:40]!r}"; continue
            if "dvidshub.net" in link and "/news/" not in link: continue      # photos and videos have no article
            kept.append({"title": title, "link": link, "when": moment, "synopsis": synopsis_of(item["text"], title), "source": source})
        except Exception: continue                                            # skip one odd story, keep the rest
    if items and not kept and odd: return None, odd
    return kept, None

def read_all(sources, getter):
    """Reads different sites at the same time, but each single site one feed at a time with a rest between.
    When a site says "too many requests", the rest of its feeds wait for the next try, later in the morning."""
    sites = {}
    for s in sources: sites.setdefault(urlsplit(s["feed"]).hostname, []).append(s)
    def one_site(group):
        found = {}
        busy = False
        for n, s in enumerate(group):
            if busy: found[s["id"]] = (None, "left for the next try, the site is busy"); continue
            if n and getter is fetch: time.sleep(REST)
            found[s["id"]] = read_source(s, getter); busy = (found[s["id"]][1] or "").endswith(" 429")
        return found
    every = {}
    with ThreadPoolExecutor(8) as pool:
        for found in pool.map(one_site, sites.values()): every |= found
    return [every[s["id"]] for s in sources]

# ---------------------------------------------------------------- the archive
def months_before(day, months):
    total = day.year * 12 + day.month - 1 - months
    year, month = divmod(total, 12)
    return date(year, month + 1, min(day.day, calendar.monthrange(year, month + 1)[1]))

def day_folders(news):
    """Every real day folder, oldest first. Anything else in the news folder is left alone."""
    found = []
    for path in news.iterdir() if news.is_dir() else []:
        if path.is_symlink() or not path.is_dir() or not DAY_NAME.fullmatch(path.name): continue
        try: found.append((date.fromisoformat(path.name), path))
        except ValueError: continue
    return sorted(found)

def load(path):
    try:
        data = json.loads(path.read_text("utf-8"))
        return data if isinstance(data, dict) else None
    except (OSError, ValueError): return None

def save(path, data):
    """Writes a whole file or nothing, so a stopped run can't leave half a file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(data, ensure_ascii=False, indent=1) + "\n"
    if path.exists() and path.read_text("utf-8") == text: return
    temporary = path.with_suffix(".part"); temporary.write_text(text, "utf-8"); os.replace(temporary, path)

def same_title(title): return re.sub(r"[\W_]+", " ", title).casefold().strip()

def choose(candidates, seen_links, seen_titles, oldest, now, per_source, room):
    """Drops repeats and old stories, then keeps the best matches."""
    picked, count = [], {}
    ranked = []
    for s in candidates:
        if not oldest <= s["when"] <= now + timedelta(hours=14): continue
        topics, score = topics_of(s["title"], s["synopsis"], s["source"].get("always"))
        if topics: ranked.append((score, s["when"], s, topics))
    ranked.sort(key=lambda r: (r[0], r[1]), reverse=True)
    for score, _, s, topics in ranked:
        source, title = s["source"], same_title(s["title"])
        if s["link"] in seen_links or title in seen_titles or count.get(source["id"], 0) >= per_source: continue
        if len(picked) >= room: break
        seen_links.add(s["link"]); seen_titles.add(title); count[source["id"]] = count.get(source["id"], 0) + 1
        group = (branch_of(s["title"], s["synopsis"]) if source.get("sort_by_branch") else None) or source["group"]
        picked.append({"title": s["title"], "link": s["link"], "synopsis": "" if source.get("headline_only") else s["synopsis"], "source": source["name"], "group": group,
                       "topics": topics, "published": s["when"].isoformat(timespec="minutes").replace("+00:00", "Z")})
    return picked

def run(site, now, getter=fetch, check=False, config=None, say=print):
    config = config or json.loads((HERE / "sources.json").read_text("utf-8"))
    sources, news, today = config["sources"], site / "news", now.astimezone(EASTERN).date()
    today_file = news / today.isoformat() / "stories.json"
    before = None if check else load(today_file)
    todo = sources
    if before is not None:
        todo = [s for s in sources if s["id"] in before.get("unread", [])]
        if not todo: say(f"{today} is already done."); return 0
    results = read_all(todo, getter)
    candidates, unread = [], []
    for source, (stories, problem) in zip(todo, results):
        if problem: unread.append(source["id"]); say(f"  could not read  {source['name']}: {problem}")
        else: candidates += stories; say(f"  read {len(stories):4}  {source['name']}")
    if check:
        say(f"{len(todo) - len(unread)} of {len(todo)} sources answered. Nothing was saved.")
        for days in (FIRST_RUN_DAYS, 45):
            fits = choose(candidates, set(), set(), now - timedelta(days=days), now, 30, 200)
            say(f"{len(fits)} stories from the last {days} days fit the topics:")
            for s in fits: say(f"  {s['published'][:10]} [{s['group']}] {s['title']}  ({', '.join(s['topics'])})")
        left = [s for s in candidates if s["when"] > now - timedelta(days=45) and not topics_of(s["title"], s["synopsis"], s["source"].get("always"))[0]]
        say(f"{len(left)} stories from the last 45 days fit no topic:")
        for s in left: say(f"  {s['title']}")
        return 0
    if len(unread) == len(sources): say("No source answered, so nothing was changed."); return 1

    folders = day_folders(news)
    seen_links, seen_titles = set(), set()
    for _, folder in folders:
        for s in (load(folder / "stories.json") or {}).get("stories", []):
            seen_links.add(s.get("link")); seen_titles.add(same_title(s.get("title") or ""))
    look_back = FIRST_RUN_DAYS if not any(d < today for d, _ in folders) else NEWEST_DAYS
    earlier = (before or {}).get("stories", [])
    stories = earlier + choose(candidates, seen_links, seen_titles, now - timedelta(days=look_back), now, config["max_per_source"], config["max_per_day"] - len(earlier))
    stories.sort(key=lambda s: s["published"], reverse=True)
    save(today_file, {"date": today.isoformat(), "stories": stories, "unread": unread})
    say(f"{today}: {len(stories)} stories saved.")

    cutoff = months_before(today, KEEP_MONTHS)
    for day, folder in day_folders(news):
        if day >= cutoff: continue
        for leftover in ("stories.json", "stories.part"): (folder / leftover).unlink(missing_ok=True)
        try: folder.rmdir(); say(f"{day}: older than six months, deleted.")
        except OSError: say(f"{day}: holds a file this program did not make, left alone.")

    last = {s.get("id"): s.get("last_read") for s in (load(news / "index.json") or {}).get("sources", []) if isinstance(s, dict)}
    for s in todo:
        if s["id"] not in unread: last[s["id"]] = today.isoformat()
    days = []
    for day, folder in reversed(day_folders(news)):
        data = load(folder / "stories.json")
        if data is not None and day <= today: days.append({"date": day.isoformat(), "count": len(data.get("stories", []))})
    save(news / "index.json", {"updated": now.astimezone(timezone.utc).isoformat(timespec="minutes").replace("+00:00", "Z"), "days": days,
        "sources": [{"id": s["id"], "name": s["name"], "group": s["group"], "last_read": last.get(s["id"])} for s in sources]})
    return 0

if __name__ == "__main__":
    ask = argparse.ArgumentParser(description="Fills the News tab.")
    ask.add_argument("--site", type=Path, default=HERE.parent.parent, help="the website's folder")
    ask.add_argument("--check", action="store_true", help="read the feeds and report, but save nothing")
    a = ask.parse_args()
    sys.exit(run(a.site, datetime.now(timezone.utc), check=a.check))
