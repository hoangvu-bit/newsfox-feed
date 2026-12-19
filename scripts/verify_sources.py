#!/usr/bin/env python3
"""Automated official RSS source verifier for NEWSFOX.

Evaluates 49 official English news RSS/Atom candidates across 5 categories
(Technology, Science, World, Business, Lifestyle) and CEFR levels (A2-C1)
against 4 live criteria using the shared scripts/article_validator.py gate:
  1. RSS returns HTTP 200 and >= 5 valid articles with parseable timestamps,
     and latest entry is fresher than 14 days.
  2. Healthy clean cover image ratio (>= 50%, no logos/svg/ico/1x1/trackers).
  3. Downloads HTML of the 5 newest articles using polite browser headers
     and validates readable DOM body prose via trafilatura + BS4 fallback
     (never trusting JSON-LD articleBody alone).
  4. Full-text completeness rigor: at least 4/5 sample articles must pass
     all strict readability, length (220-4500 words, >= 4 paragraphs,
     >= 8 sentences), non-truncation, and anti-paywall/bot-block checks.

Outputs passing sources to scripts/approved_sources.json and prints a detailed
PASS/REJECT report.
"""

from __future__ import annotations

import argparse
import calendar
import concurrent.futures
import email.utils
import json
import logging
import os
import re
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any
from urllib.parse import urlsplit

import feedparser
import requests
from bs4 import BeautifulSoup

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from article_validator import (
    DOMAIN_MIN_DELAY,
    FETCH_TIMEOUT,
    IMAGE_EXT_RE,
    RSS_HEADERS,
    DomainPacer,
    categorize_reject_reason,
    clean_image_url,
    fetch_and_validate_article,
    is_valid_image_url,
)

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%H:%M:%S",
)
logger = logging.getLogger("newsfox.verify_sources")

ROOT_DIR = SCRIPT_DIR.parent
APPROVED_SOURCES_PATH = ROOT_DIR / "scripts" / "approved_sources.json"

RSS_REQUEST_TIMEOUT = 15
MIN_VALID_RSS_ITEMS = 5
SAMPLE_ARTICLE_COUNT = 5
MIN_PASSING_SAMPLES = 4
MIN_IMAGE_RATIO = 0.50
MAX_STALE_DAYS = 14
MIN_APPROVED_SOURCES_SAFEGUARD = 10
VERIFY_WORKERS = 5

CATEGORIES = [
    "Technology",
    "Science",
    "World",
    "Business",
    "Lifestyle",
]


@dataclass(frozen=True)
class CandidateFeed:
    source: str
    url: str
    category: str
    cefr: str


# 49 official English news RSS/Atom candidates across 5 categories
CANDIDATE_FEEDS: list[CandidateFeed] = [
    # --- Technology (11) ---
    CandidateFeed("NPR Technology", "https://feeds.npr.org/1019/rss.xml", "Technology", "B1"),
    CandidateFeed("Global News Tech", "https://globalnews.ca/tech/feed/", "Technology", "B1"),
    CandidateFeed("BBC Technology", "https://feeds.bbci.co.uk/news/technology/rss.xml", "Technology", "B2"),
    CandidateFeed("CBC Technology", "https://www.cbc.ca/webfeed/rss/rss-technology", "Technology", "B2"),
    CandidateFeed("ZDNet", "https://www.zdnet.com/news/rss.xml", "Technology", "B2"),
    CandidateFeed("TechRadar", "https://www.techradar.com/rss", "Technology", "B2"),
    CandidateFeed("The Guardian Tech", "https://www.theguardian.com/uk/technology/rss", "Technology", "B2"),
    CandidateFeed("TechCrunch", "https://techcrunch.com/feed/", "Technology", "B2"),
    CandidateFeed("Ars Technica", "https://feeds.arstechnica.com/arstechnica/technology-lab", "Technology", "C1"),
    CandidateFeed("MIT News AI & Tech", "https://news.mit.edu/topic/mitartificial-intelligence2-rss.xml", "Technology", "C1"),
    CandidateFeed("IEEE Spectrum", "https://spectrum.ieee.org/feeds/feed.rss", "Technology", "C1"),
    # --- Science (9) ---
    CandidateFeed("NPR Science", "https://feeds.npr.org/1007/rss.xml", "Science", "B1"),
    CandidateFeed("BBC Science", "https://feeds.bbci.co.uk/news/science_and_environment/rss.xml", "Science", "B2"),
    CandidateFeed("Space.com", "https://www.space.com/feeds/all", "Science", "B2"),
    CandidateFeed("Live Science", "https://www.livescience.com/feeds/all", "Science", "B2"),
    CandidateFeed("The Guardian Science", "https://www.theguardian.com/science/rss", "Science", "B2"),
    CandidateFeed("The Conversation", "https://theconversation.com/global/articles.atom", "Science", "C1"),
    CandidateFeed("NASA News", "https://www.nasa.gov/news-release/feed/", "Science", "C1"),
    CandidateFeed("ScienceDaily", "https://www.sciencedaily.com/rss/top/science.xml", "Science", "C1"),
    CandidateFeed("Phys.org", "https://phys.org/rss-feed/", "Science", "C1"),
    # --- World (13) ---
    CandidateFeed("VOA Learning English", "https://learningenglish.voanews.com/api/zkm-ql-vomx-tpej-rqi", "World", "A2"),
    CandidateFeed("VnExpress International", "https://e.vnexpress.net/rss/news.rss", "World", "B1"),
    CandidateFeed("CNA World", "https://www.channelnewsasia.com/api/v1/rss-outbound-feed?_format=xml&category=6311", "World", "B1"),
    CandidateFeed("NHK World-Japan", "https://www3.nhk.or.jp/nhkworld/en/news/rss/", "World", "B1"),
    CandidateFeed("NPR World", "https://feeds.npr.org/1004/rss.xml", "World", "B1"),
    CandidateFeed("BBC World", "https://feeds.bbci.co.uk/news/world/rss.xml", "World", "B2"),
    CandidateFeed("ABC News Australia", "https://www.abc.net.au/news/feed/2942460/rss.xml", "World", "B2"),
    CandidateFeed("CBC World", "https://www.cbc.ca/webfeed/rss/rss-world", "World", "B2"),
    CandidateFeed("The Guardian World", "https://www.theguardian.com/world/rss", "World", "B2"),
    CandidateFeed("DW (Deutsche Welle)", "https://rss.dw.com/xml/rss-en-world", "World", "B2"),
    CandidateFeed("France 24", "https://www.france24.com/en/rss", "World", "B2"),
    CandidateFeed("Al Jazeera English", "https://www.aljazeera.com/xml/rss/all.xml", "World", "B2"),
    CandidateFeed("PBS NewsHour World", "https://www.pbs.org/newshour/feeds/rss/world", "World", "B2"),
    # --- Business (8) ---
    CandidateFeed("VnExpress Business", "https://e.vnexpress.net/rss/business.rss", "Business", "B1"),
    CandidateFeed("CNA Business", "https://www.channelnewsasia.com/api/v1/rss-outbound-feed?_format=xml&category=6936", "Business", "B1"),
    CandidateFeed("NPR Business", "https://feeds.npr.org/1006/rss.xml", "Business", "B1"),
    CandidateFeed("BBC Business", "https://feeds.bbci.co.uk/news/business/rss.xml", "Business", "B2"),
    CandidateFeed("ABC News Australia Business", "https://www.abc.net.au/news/feed/51892/rss.xml", "Business", "B2"),
    CandidateFeed("CBC Business", "https://www.cbc.ca/webfeed/rss/rss-business", "Business", "B2"),
    CandidateFeed("The Guardian Business", "https://www.theguardian.com/uk/business/rss", "Business", "B2"),
    CandidateFeed("PBS NewsHour Economy", "https://www.pbs.org/newshour/feeds/rss/economy", "Business", "B2"),
    # --- Lifestyle (8) ---
    CandidateFeed("VnExpress Life", "https://e.vnexpress.net/rss/life.rss", "Lifestyle", "A2"),
    CandidateFeed("VnExpress Travel", "https://e.vnexpress.net/rss/travel.rss", "Lifestyle", "A2"),
    CandidateFeed("Global News Lifestyle", "https://globalnews.ca/lifestyle/feed/", "Lifestyle", "A2"),
    CandidateFeed("NPR Health & Life", "https://feeds.npr.org/1128/rss.xml", "Lifestyle", "B1"),
    CandidateFeed("Global News Health", "https://globalnews.ca/health/feed/", "Lifestyle", "B1"),
    CandidateFeed("CBC Health", "https://www.cbc.ca/webfeed/rss/rss-health", "Lifestyle", "B2"),
    CandidateFeed("BBC Health", "https://feeds.bbci.co.uk/news/health/rss.xml", "Lifestyle", "B2"),
    CandidateFeed("The Guardian Life & Style", "https://www.theguardian.com/lifeandstyle/rss", "Lifestyle", "B2"),
]

BLOCKED_HOSTS = {
    "youtube.com",
    "youtu.be",
    "vimeo.com",
    "dailymotion.com",
    "tiktok.com",
    "podcasts.apple.com",
    "open.spotify.com",
    "soundcloud.com",
}

BLOCKED_PATH_RE = re.compile(
    r"/(video|videos|av|podcast|podcasts|audio|live|liveblog|sounds|iplayer|watch|watch_[^/]*|player|tv|radio)(/|$)"
    r"|\.(mp3|mp4|m3u8|wav|mov|webm)(\?|$)",
    re.IGNORECASE,
)

BLOCKED_TITLE_PREFIX_RE = re.compile(
    r"^(watch|listen|video|podcast|live|audio)(\s*[:|\-–—]|\s+newsround\b)",
    re.IGNORECASE,
)


@dataclass
class VerificationResult:
    candidate: CandidateFeed
    passed: bool
    reason: str
    domain: str = ""
    valid_rss_items: int = 0
    image_ratio: float = 0.0
    passed_samples: int = 0
    tested_samples: int = 0
    avg_word_count: int = 0
    latest_published: str = ""


def is_blocked_media_link(url: str, title: str) -> bool:
    parts = urlsplit(url)
    host = parts.netloc.lower().removeprefix("www.").removeprefix("m.")
    if host in BLOCKED_HOSTS or any(host.endswith(f".{h}") for h in BLOCKED_HOSTS):
        return True
    if BLOCKED_PATH_RE.search(parts.path or ""):
        return True
    if BLOCKED_TITLE_PREFIX_RE.search(title or ""):
        return True
    return False


def extract_rss_image(entry: dict[str, Any], article_url: str) -> str:
    for item in entry.get("media_content") or []:
        if not isinstance(item, dict):
            continue
        url = clean_image_url(item.get("url", ""), article_url)
        medium = (item.get("medium") or "").lower()
        mime = (item.get("type") or "").lower()
        if medium in ("video", "audio") or mime.startswith(("video/", "audio/")):
            continue
        if medium and medium != "image" and not mime.startswith("image/") and not IMAGE_EXT_RE.search(url):
            continue
        if is_valid_image_url(url, item.get("width"), item.get("height")):
            return url

    for item in entry.get("media_thumbnail") or []:
        if not isinstance(item, dict):
            continue
        url = clean_image_url(item.get("url", ""), article_url)
        if is_valid_image_url(url, item.get("width"), item.get("height")):
            return url

    enclosures = list(entry.get("enclosures") or [])
    for lnk in entry.get("links") or []:
        if isinstance(lnk, dict) and lnk.get("rel") == "enclosure":
            enclosures.append(lnk)
    for enc in enclosures:
        if not isinstance(enc, dict):
            continue
        url = clean_image_url(enc.get("href") or enc.get("url") or "", article_url)
        mime = (enc.get("type") or "").lower()
        if mime and not mime.startswith("image/"):
            continue
        if not mime and not IMAGE_EXT_RE.search(url):
            continue
        if is_valid_image_url(url):
            return url

    html_blobs: list[str] = []
    if entry.get("summary"):
        html_blobs.append(str(entry["summary"]))
    if entry.get("description") and entry.get("description") != entry.get("summary"):
        html_blobs.append(str(entry["description"]))
    for c in entry.get("content") or []:
        if isinstance(c, dict) and c.get("value"):
            html_blobs.append(str(c["value"]))
    for blob in html_blobs:
        if "<img" not in blob.lower():
            continue
        soup = BeautifulSoup(blob, "html.parser")
        for img in soup.find_all("img"):
            raw_src = img.get("src") or img.get("data-src") or img.get("data-original") or ""
            url = clean_image_url(str(raw_src), article_url)
            if is_valid_image_url(url, img.get("width"), img.get("height")):
                return url
    return ""


def parse_strict_timestamp(entry: dict[str, Any]) -> datetime | None:
    """Parse entry timestamp strictly; return None if missing or invalid."""
    for field_name in ("published_parsed", "updated_parsed", "created_parsed"):
        st = entry.get(field_name)
        if st:
            try:
                return datetime.fromtimestamp(calendar.timegm(st), tz=timezone.utc)
            except (OverflowError, OSError, ValueError):
                pass
    for field_name in ("published", "updated", "created"):
        raw = entry.get(field_name)
        if not raw:
            continue
        raw_str = str(raw).strip()
        try:
            dt = email.utils.parsedate_to_datetime(raw_str)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return dt.astimezone(timezone.utc)
        except (TypeError, ValueError):
            pass
        try:
            dt = datetime.fromisoformat(raw_str.replace("Z", "+00:00"))
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return dt.astimezone(timezone.utc)
        except ValueError:
            pass
    return None


def extract_domain(url: str) -> str:
    host = urlsplit(url).netloc.lower().strip()
    if ":" in host:
        host = host.split(":", 1)[0]
    for prefix in ("www.", "m.", "amp.", "feeds."):
        if host.startswith(prefix):
            host = host[len(prefix) :]
    # Normalize multi-subdomain institutional hosts so all sibling articles match
    if host.endswith(".nasa.gov"):
        return "nasa.gov"
    return host


def verify_candidate(
    candidate: CandidateFeed,
    now_utc: datetime,
    pacer: DomainPacer,
) -> VerificationResult:
    session = requests.Session()
    try:
        try:
            resp = session.get(candidate.url, headers=RSS_HEADERS, timeout=RSS_REQUEST_TIMEOUT)
        except requests.Timeout:
            return VerificationResult(candidate, False, "RSS timeout")
        except requests.RequestException as exc:
            return VerificationResult(candidate, False, f"RSS HTTP error ({type(exc).__name__})")

        if resp.status_code != 200:
            return VerificationResult(candidate, False, f"RSS HTTP {resp.status_code}")

        parsed = feedparser.parse(resp.content)
        entries = parsed.get("entries") or []
        if not entries:
            return VerificationResult(candidate, False, "RSS empty/invalid XML")

        valid_entries: list[tuple[datetime, str, str, str]] = []  # (dt, url, title, image_url)
        seen_urls: set[str] = set()
        for entry in entries:
            title = str(entry.get("title") or "").strip()
            link = str(entry.get("link") or "").strip()
            if not link and entry.get("links"):
                for lnk in entry["links"]:
                    if isinstance(lnk, dict) and lnk.get("rel") == "alternate" and lnk.get("href"):
                        link = str(lnk["href"]).strip()
                        break
            if not title or not link or not link.startswith(("http://", "https://")):
                continue
            if link in seen_urls:
                continue
            if is_blocked_media_link(link, title):
                continue
            dt = parse_strict_timestamp(entry)
            if dt is None:
                continue
            seen_urls.add(link)
            img = extract_rss_image(entry, link)
            valid_entries.append((dt, link, title, img))

        if len(valid_entries) < MIN_VALID_RSS_ITEMS:
            return VerificationResult(
                candidate,
                False,
                f"RSS too few valid items ({len(valid_entries)} < {MIN_VALID_RSS_ITEMS})",
                valid_rss_items=len(valid_entries),
            )

        valid_entries.sort(key=lambda x: x[0], reverse=True)
        latest_dt = valid_entries[0][0]
        latest_str = latest_dt.strftime("%Y-%m-%d")

        # Determine canonical publisher domain from actual article URLs
        domain_counts = Counter(extract_domain(u) for _, u, _, _ in valid_entries if extract_domain(u))
        domain = domain_counts.most_common(1)[0][0] if domain_counts else extract_domain(candidate.url)

        # Reject stale/frozen feeds (e.g. VOA frozen since 2025)
        if latest_dt < now_utc - timedelta(days=MAX_STALE_DAYS):
            return VerificationResult(
                candidate,
                False,
                f"RSS stale (latest {latest_str})",
                domain=domain,
                valid_rss_items=len(valid_entries),
                latest_published=latest_str,
            )

        # Criterion 2: cover image ratio
        with_img = sum(1 for _, _, _, img in valid_entries if img)
        image_ratio = with_img / len(valid_entries)
        if image_ratio < MIN_IMAGE_RATIO:
            return VerificationResult(
                candidate,
                False,
                f"low cover image ratio ({with_img}/{len(valid_entries)} = {image_ratio:.0%})",
                domain=domain,
                valid_rss_items=len(valid_entries),
                image_ratio=image_ratio,
                latest_published=latest_str,
            )

        # Criteria 3 & 4: strict per-article validation on 5 newest articles (>= 4/5 must pass)
        samples = valid_entries[:SAMPLE_ARTICLE_COUNT]
        passed_count = 0
        passed_word_counts: list[int] = []
        fail_reasons: Counter[str] = Counter()

        for _, sample_url, sample_title, _ in samples:
            accepted, reason, meta = fetch_and_validate_article(
                url=sample_url,
                title=sample_title,
                session=session,
                domain_pacer=pacer,
                timeout=FETCH_TIMEOUT,
            )
            if accepted:
                passed_count += 1
                wc = int(meta.get("word_count") or 0)
                if wc > 0:
                    passed_word_counts.append(wc)
            else:
                fail_reasons[categorize_reject_reason(reason)] += 1

        avg_wc = (
            int(round(sum(passed_word_counts) / len(passed_word_counts)))
            if passed_word_counts
            else 0
        )

        if passed_count < MIN_PASSING_SAMPLES:
            reason_summary = ", ".join(f"{k}:{v}" for k, v in fail_reasons.most_common())
            return VerificationResult(
                candidate,
                False,
                f"strict full-text {passed_count}/{len(samples)} (< {MIN_PASSING_SAMPLES}): {reason_summary}",
                domain=domain,
                valid_rss_items=len(valid_entries),
                image_ratio=image_ratio,
                passed_samples=passed_count,
                tested_samples=len(samples),
                avg_word_count=avg_wc,
                latest_published=latest_str,
            )

        return VerificationResult(
            candidate,
            True,
            f"OK ({passed_count}/{len(samples)})",
            domain=domain,
            valid_rss_items=len(valid_entries),
            image_ratio=image_ratio,
            passed_samples=passed_count,
            tested_samples=len(samples),
            avg_word_count=avg_wc,
            latest_published=latest_str,
        )
    finally:
        session.close()


def write_approved_sources(approved: list[dict[str, Any]], force: bool = False) -> bool:
    """Atomically write scripts/approved_sources.json.
    Skips rewriting if the approved source identities (url, source, domain,
    category, cefr, sourceTier) are unchanged so weekly CI avoids no-op commits.
    """
    def _identity_key(items: list[dict[str, Any]]) -> list[tuple[str, ...]]:
        return [
            (
                str(x.get("url") or ""),
                str(x.get("source") or ""),
                str(x.get("domain") or ""),
                str(x.get("category") or ""),
                str(x.get("cefr") or ""),
                str(x.get("sourceTier") or ""),
            )
            for x in items
        ]

    if not force and APPROVED_SOURCES_PATH.exists():
        try:
            existing = json.loads(APPROVED_SOURCES_PATH.read_text(encoding="utf-8"))
            if isinstance(existing, list) and _identity_key(existing) == _identity_key(approved):
                logger.info(
                    "Approved source list unchanged (%d sources); keeping %s untouched.",
                    len(approved),
                    APPROVED_SOURCES_PATH.name,
                )
                return False
        except (OSError, json.JSONDecodeError):
            pass

    content = json.dumps(approved, ensure_ascii=False, indent=2) + "\n"
    fd, tmp_name = tempfile.mkstemp(
        dir=str(APPROVED_SOURCES_PATH.parent),
        prefix=".approved_sources_",
        suffix=".tmp",
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(content)
        os.replace(tmp_name, APPROVED_SOURCES_PATH)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify official RSS sources for NEWSFOX.")
    parser.add_argument(
        "--force",
        action="store_true",
        help="Rewrite scripts/approved_sources.json even if source identities are unchanged.",
    )
    args = parser.parse_args()

    now_utc = datetime.now(timezone.utc).replace(microsecond=0)
    verified_at = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    logger.info(
        "Verifying %d official RSS candidate sources (%d samples/source, >= %d/%d required)...",
        len(CANDIDATE_FEEDS),
        SAMPLE_ARTICLE_COUNT,
        MIN_PASSING_SAMPLES,
        SAMPLE_ARTICLE_COUNT,
    )

    pacer = DomainPacer(min_delay=DOMAIN_MIN_DELAY)
    results_by_url: dict[str, VerificationResult] = {}

    with concurrent.futures.ThreadPoolExecutor(max_workers=VERIFY_WORKERS) as executor:
        futures = {
            executor.submit(verify_candidate, cand, now_utc, pacer): cand.url
            for cand in CANDIDATE_FEEDS
        }
        for future in concurrent.futures.as_completed(futures):
            res = future.result()
            results_by_url[res.candidate.url] = res

    # Preserve deterministic candidate ordering
    results = [results_by_url[c.url] for c in CANDIDATE_FEEDS]

    # Print formatted report table
    print("\n" + "=" * 134)
    print(
        f"{'STATUS':<7} | {'CATEGORY':<10} | {'CEFR':<4} | {'SOURCE':<27} | "
        f"{'DOMAIN':<20} | {'RSS':>3} | {'IMG%':>4} | {'PASS':>4} | {'AVG_W':>5} | REASON"
    )
    print("-" * 134)
    for res in results:
        status = "PASS" if res.passed else "REJECT"
        img_pct = f"{res.image_ratio * 100:3.0f}%" if res.valid_rss_items else "  -"
        sample_str = f"{res.passed_samples}/{res.tested_samples}" if res.tested_samples else "  -"
        print(
            f"{status:<7} | {res.candidate.category:<10} | {res.candidate.cefr:<4} | "
            f"{res.candidate.source:<27} | {res.domain[:20]:<20} | "
            f"{res.valid_rss_items:>3} | {img_pct:>4} | {sample_str:>4} | {res.avg_word_count:>5} | {res.reason}"
        )
    print("=" * 134)

    approved = [
        {
            "url": res.candidate.url,
            "source": res.candidate.source,
            "domain": res.domain,
            "category": res.candidate.category,
            "cefr": res.candidate.cefr,
            "sourceTier": "official",
            "avgWordCount": res.avg_word_count,
            "passRate": f"{res.passed_samples}/{res.tested_samples}",
            "verifiedAt": verified_at,
        }
        for res in results
        if res.passed
    ]

    pass_by_cat = Counter(r.candidate.category for r in results if r.passed)
    fail_by_cat = Counter(r.candidate.category for r in results if not r.passed)
    pass_by_cefr = Counter(r.candidate.cefr for r in results if r.passed)

    print("\n=== VERIFICATION SUMMARY ===")
    print(f"Total tested: {len(results)} | PASS: {len(approved)} | REJECT: {len(results) - len(approved)}")
    for cat in CATEGORIES:
        print(f"  - {cat:<10}: {pass_by_cat.get(cat, 0):2d} PASS, {fail_by_cat.get(cat, 0):2d} REJECT")
    print(
        "By CEFR (PASS): "
        + ", ".join(f"{lvl}={pass_by_cefr.get(lvl, 0)}" for lvl in ("A2", "B1", "B2", "C1"))
    )

    if len(approved) < MIN_APPROVED_SOURCES_SAFEGUARD:
        logger.error(
            "Only %d sources passed (minimum safeguard: %d). Aborting without overwriting %s.",
            len(approved),
            MIN_APPROVED_SOURCES_SAFEGUARD,
            APPROVED_SOURCES_PATH,
        )
        return 1

    changed = write_approved_sources(approved, force=args.force)
    print(f"Approved sources file: {APPROVED_SOURCES_PATH} (updated={changed})")

    under_min = [c for c in CATEGORIES if pass_by_cat.get(c, 0) < 3]
    if under_min:
        logger.warning("Categories with < 3 PASS sources: %s", ", ".join(under_min))
    return 0


if __name__ == "__main__":
    sys.exit(main())
