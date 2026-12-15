"""
--- yaml
title: feed_manager
file_name: feed_manager.py
file_location: ~/anomalon/anomalon_kernel/application/services/feed_manager.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

FeedManager — Polls RSS feeds and queues URLs into news.site_scrape_urls.

Reads: news.sources WHERE is_active = true AND feed_url IS NOT NULL
Writes: news.site_scrape_urls (status='pending')
Dedup: ON CONFLICT (source_id, url) DO NOTHING
Updates: news.sources.last_ingested_at

Sprint 131 STORY-131-001. Do not import from anomalon_kernel.application.services.service_lib.
"""

from __future__ import annotations

import argparse
import asyncio
import logging
import sys
from typing import Any
from uuid import UUID

import asyncpg

from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from anomalon_kernel.application.services.news.rss_parser import parse_feed
from anomalon_kernel.infrastructure.settings import get_settings

logger = logging.getLogger(__name__)


def _news_db_url() -> str:
    """Async connection URL for news database (asyncpg format)."""
    s = get_settings()
    return f"postgresql://{s.pg_user}:{s.pg_password}@{s.pg_host}:{s.pg_port}/news"


def _source_id_to_bigint(source_id: Any) -> int:
    """Coerce source_id to BIGINT for site_scrape_urls. Handles UUID if sources use UUID."""
    if isinstance(source_id, int):
        return source_id
    if isinstance(source_id, UUID):
        return source_id.int % (2**63)
    return int(source_id)


class FeedManager(Engine):
    """Polls RSS feeds and inserts new URLs into the scraping queue.

    Reads: news.sources WHERE is_active = true AND feed_url IS NOT NULL
    Writes: news.site_scrape_urls (status='pending')
    Dedup: ON CONFLICT (source_id, url) DO NOTHING
    """

    name = "feed_manager"

    def __init__(
        self,
        registry: Any = None,
        worker_id: int = 0,
        poll_interval: float = 300.0,
        pool: asyncpg.Pool | None = None,
    ) -> None:
        super().__init__(registry, worker_id, poll_interval)
        self._pool = pool
        self._owns_pool = pool is None

    async def _get_pool(self) -> asyncpg.Pool:
        if self._pool is not None:
            return self._pool
        self._pool = await asyncpg.create_pool(_news_db_url(), min_size=1, max_size=4)
        return self._pool

    async def _close_pool(self) -> None:
        if self._pool and self._owns_pool:
            await self._pool.close()
            self._pool = None

    async def _get_active_sources(self, conn: asyncpg.Connection) -> list[dict[str, Any]]:
        rows = await conn.fetch(
            """
            SELECT source_id, code, name, feed_url
            FROM news.sources
            WHERE is_active = true AND feed_url IS NOT NULL
            ORDER BY name
            """
        )
        return [
            {
                "source_id": r["source_id"],
                "code": r["code"],
                "name": r["name"],
                "feed_url": r["feed_url"],
            }
            for r in rows
        ]

    async def _insert_urls(
        self,
        conn: asyncpg.Connection,
        source_id: Any,
        code: str,
        entries: list[dict[str, str]],
    ) -> int:
        sid = _source_id_to_bigint(source_id)
        # Extract URLs and batch insert for better performance
        urls = []
        for e in entries:
            url = e.get("url") or e.get("link")
            if url:
                urls.append(url)

        if not urls:
            return 0

        # Use executemany for batch insert
        records = [(sid, code, url, "pending") for url in urls]
        await conn.executemany(
            """
            INSERT INTO news.site_scrape_urls (source_id, code, url, status)
            VALUES ($1, $2, $3, $4)
            ON CONFLICT (source_id, url) DO NOTHING
            """,
            records,
        )
        # executemany returns None on success; count actual insertions would require separate query
        # For now, return the number of URLs attempted (conservative estimate)
        return len(urls)

    async def _update_last_ingested(self, conn: asyncpg.Connection, source_id: Any) -> None:
        await conn.execute(
            """
            UPDATE news.sources
            SET last_ingested_at = NOW()
            WHERE source_id = $1
            """,
            source_id,
        )

    async def run_once(self) -> bool:
        pool = await self._get_pool()
        total_new = 0
        async with pool.acquire() as conn:
            sources = await self._get_active_sources(conn)
            if not sources:
                return False
            for source in sources:
                try:
                    _, documents = parse_feed(source["feed_url"])
                    entries = [{"url": d.url, "title": d.title} for d in documents]
                    inserted = await self._insert_urls(conn, source["source_id"], source["code"], entries)
                    total_new += inserted
                    await self._update_last_ingested(conn, source["source_id"])
                except Exception as e:
                    logger.warning(
                        "Feed failed for source %s (%s): %s",
                        source["code"],
                        source["feed_url"],
                        e,
                        exc_info=True,
                    )
        return total_new > 0

    async def process(self, input: EngineInput) -> EngineOutput:
        had = await self.run_once()
        return EngineOutput(
            request_id=input.request_id,
            result={"urls_queued": had},
            success=True,
        )


def _main() -> None:
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    )
    parser = argparse.ArgumentParser(description="FeedManager: poll RSS feeds into site_scrape_urls")
    parser.add_argument("--once", action="store_true", help="Run once and exit")
    parser.add_argument("--interval", type=float, default=300.0, help="Poll interval in seconds")
    args = parser.parse_args()

    async def run() -> None:
        engine = FeedManager(worker_id=0, poll_interval=args.interval)
        try:
            if args.once:
                await engine.run_once()
            else:
                await engine.run_forever()
        finally:
            await engine._close_pool()

    asyncio.run(run())
    sys.exit(0)


if __name__ == "__main__":
    _main()
