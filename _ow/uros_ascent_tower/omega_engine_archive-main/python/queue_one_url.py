"""
--- yaml
title: queue_one_url
file_name: queue_one_url.py
file_location: ~/anomalon/anomalon_kernel/application/services/news/queue_one_url.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

One-time: queue a single URL into news.site_scrape_urls for the existing pipeline.

The News pipeline already has a workflow: URLs in site_scrape_urls (status='pending')
are picked up by ScrapeWorker → raw_scrapes → TextProcessor → text_blobs →
ClaimsJudge → claims/claim_scores. This module only adds one URL to the queue.

Usage:
  python -m backend.news.queue_one_url <URL> [--source-code CODE]

Requires: News DB (settings: pg_* pointing at DB 'news'), and a row in news.sources
with the given source_code (e.g. from scripts/seed_news_sources.py). If
--source-code manual and no 'manual' source exists, a single one-off source is
created so the queue works without seeding.
"""

from __future__ import annotations

import argparse
import asyncio
import logging
from typing import Any
from uuid import UUID, uuid4

from sqlalchemy import text
from sqlalchemy.ext.asyncio import AsyncSession

from anomalon_kernel.infrastructure.connections.db_connections import get_database_registry

logger = logging.getLogger(__name__)

DEFAULT_SOURCE_CODE = "manual"


def _source_id_to_bigint(source_id: Any) -> int:
    if isinstance(source_id, int):
        return source_id
    if isinstance(source_id, UUID):
        return source_id.int % (2**63)
    return int(source_id)



async def _ensure_manual_source(session: AsyncSession) -> int:
    """Ensure a source with code 'manual' exists; return its source_id as bigint."""
    result = await session.execute(
        text("SELECT source_id FROM news.sources WHERE code = :code"),
        {"code": DEFAULT_SOURCE_CODE}
    )
    row = result.fetchone()

    if row:
        return _source_id_to_bigint(row.source_id)
    
    # Insert minimal one-off source (no feed_url)
    source_id = uuid4()
    await session.execute(
        text("""
        INSERT INTO news.sources (source_id, name, code, tier, language, country, feed_url, is_adversarial, is_active)
        VALUES (:sid, :name, :code, :tier, :lang, :country, :url, :adv, :act)
        """),
        {
            "sid": source_id,
            "name": "Manual / one-off",
            "code": DEFAULT_SOURCE_CODE,
            "tier": 4,
            "lang": "en",
            "country": "USA",
            "url": None,
            "adv": False,
            "act": True,
        }
    )
    logger.info("Created one-off source code=%s for queue_one_url", DEFAULT_SOURCE_CODE)
    return _source_id_to_bigint(source_id)


async def _queue_one_url_impl(url: str, source_code: str = DEFAULT_SOURCE_CODE) -> dict[str, Any]:
    """Implementation of queue_one_url (Async)."""
    url = (url or "").strip()
    if not url:
        return {"queued": False, "site_scrape_url_id": None, "message": "URL is empty"}

    registry = get_database_registry()
    try:
        async with registry.get_session("news") as session:
             async with session.begin():  # Explicit transaction context
                if source_code == DEFAULT_SOURCE_CODE:
                    source_id_bigint = await _ensure_manual_source(session)
                    code = DEFAULT_SOURCE_CODE
                else:
                    result = await session.execute(
                        text("SELECT source_id FROM news.sources WHERE code = :code"),
                        {"code": source_code}
                    )
                    row = result.fetchone()
                    
                    if not row:
                        return {
                            "queued": False,
                            "site_scrape_url_id": None,
                            "message": f"No source with code={source_code!r}. Run seed_news_sources or use --source-code manual.",
                        }
                    source_id_bigint = _source_id_to_bigint(row.source_id)
                    code = source_code
    
                # Insert or re-queue; ON CONFLICT (source_id, url) DO UPDATE so we get RETURNING id
                result = await session.execute(
                    text("""
                    INSERT INTO news.site_scrape_urls (source_id, code, url, status)
                    VALUES (:sid, :code, :url, 'pending')
                    ON CONFLICT (source_id, url) DO UPDATE SET status = 'pending', retry_count = 0
                    RETURNING id
                    """),
                    {
                        "sid": source_id_bigint,
                        "code": code,
                        "url": url
                    }
                )
                row = result.fetchone()
                
                site_scrape_url_id = int(row.id) if row else None
                # session.begin() auto-commits on exit if no exception

                if site_scrape_url_id:
                    return {
                        "queued": True,
                        "site_scrape_url_id": site_scrape_url_id,
                        "message": f"URL queued (id={site_scrape_url_id}). Run ScrapeWorker then TextProcessor then ClaimsJudge.",
                    }
                return {
                    "queued": False,
                    "site_scrape_url_id": None,
                    "message": "Insert failed (no row returned).",
                }
            
    except Exception as e:
        logger.error(f"Database error: {e}")
        return {
            "queued": False,
            "site_scrape_url_id": None,
            "message": f"Database error: {str(e)}",
        }


async def queue_one_url(
    url: str,
    source_code: str = DEFAULT_SOURCE_CODE,
) -> dict[str, Any]:
    """Queue a single URL into news.site_scrape_urls (status='pending').

    The existing ScrapeWorker will pick it up; then TextProcessor and ClaimsJudge
    run as usual. Duplicate (source_id, url) is skipped.

    Args:
        url: Full URL to scrape.
        source_code: Code from news.sources (e.g. 'reuters', 'bbc'). If 'manual'
            and no such source exists, a one-off source is created.

    Returns:
        Dict with: queued (bool), site_scrape_url_id (int | None), message (str).
    """
    return await _queue_one_url_impl(url, source_code)


def _main() -> None:
    logging.basicConfig(
        level=logging.INFO,
        format="%(levelname)s: %(message)s",
    )
    parser = argparse.ArgumentParser(
        description="Queue one URL into news.site_scrape_urls for the existing scrape pipeline."
    )
    parser.add_argument("url", help="URL to scrape (e.g. article page)")
    parser.add_argument(
        "--source-code",
        default=DEFAULT_SOURCE_CODE,
        help=f"Source code from news.sources (default: {DEFAULT_SOURCE_CODE}; creates one-off source if missing)",
    )
    args = parser.parse_args()
    result = asyncio.run(queue_one_url(args.url, args.source_code))
    if result["queued"]:
        print(result["message"])
    else:
        logger.error(result["message"])
        raise SystemExit(1)


if __name__ == "__main__":
    _main()
