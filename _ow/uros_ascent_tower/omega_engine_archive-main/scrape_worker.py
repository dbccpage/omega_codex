"""
--- yaml
title: scrape_worker
file_name: scrape_worker.py
file_location: ~/anomalon/anomalon_kernel/application/services/scrape_worker.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

ScrapeWorker — Fetches HTML for pending URLs and stores in news.raw_scrapes.

Reads: news.site_scrape_urls WHERE status='pending' (FOR UPDATE SKIP LOCKED)
Writes: news.raw_scrapes
Updates: site_scrape_urls.status -> 'scraped' | 'error'

Sprint 131 STORY-131-002. Do not import from anomalon_kernel.application.services.service_lib.
"""

from __future__ import annotations

import argparse
import asyncio
import json
import sys
from typing import Any
from urllib.parse import urlparse

import aiohttp
import asyncpg
import structlog

from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from anomalon_kernel.infrastructure.logging.logging_config import configure_logging
from anomalon_kernel.infrastructure.settings import get_settings

logger = structlog.get_logger(__name__)

DEFAULT_CONCURRENT_PER_DOMAIN = 5
DOMAIN_LIMITS: dict[str, int] = {
    "nytimes.com": 2,
    "reuters.com": 3,
    "cnn.com": 5,
    "bbc.com": 5,
    "washingtonpost.com": 3,
}
USER_AGENTS = [
    "Mozilla/5.0 (compatible; NewsPipelineBot/2.0; +https://anomalon.ai/bot)",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
]

_domain_semaphores: dict[str, asyncio.Semaphore] = {}


def _news_db_url() -> str:
    s = get_settings()
    # asyncpg requires postgresql:// or postgresql+asyncpg://
    # settings.news_database_url returns postgresql+psycopg://...
    return s.news_database_url.replace("+psycopg", "+asyncpg")


def _extract_domain(url: str) -> str:
    """Extract registrable-style domain for concurrency limits (strip www., strip port)."""
    try:
        parsed = urlparse(url)
        netloc = (parsed.netloc or "").lower()
        if not netloc:
            return "unknown"
        # Strip port (e.g. example.com:443 -> example.com)
        if ":" in netloc:
            netloc = netloc.split(":")[0]
        # Strip leading www. so www.nytimes.com matches DOMAIN_LIMITS["nytimes.com"]
        if netloc.startswith("www."):
            netloc = netloc[4:]
        return netloc
    except Exception:
        return "unknown"


def _get_domain_semaphore(domain: str) -> asyncio.Semaphore:
    if domain not in _domain_semaphores:
        limit = DOMAIN_LIMITS.get(domain, DEFAULT_CONCURRENT_PER_DOMAIN)
        _domain_semaphores[domain] = asyncio.Semaphore(limit)
    return _domain_semaphores[domain]


class ScrapeWorker(Engine):
    """Fetches HTML for pending URLs and stores in raw_scrapes.

    Reads: news.site_scrape_urls WHERE status='pending' (FOR UPDATE SKIP LOCKED)
    Writes: news.raw_scrapes
    Updates: site_scrape_urls.status -> 'scraped' | 'error'
    """

    name = "scrape_worker"

    timeout_seconds: int = 30
    max_response_size: int = 10 * 1024 * 1024  # 10 MB

    def __init__(
        self,
        registry: Any = None,
        worker_id: int = 0,
        poll_interval: float = 1.0,
        pool: asyncpg.Pool | None = None,
        user_agent_rotation: list[str] | None = None,
    ) -> None:
        super().__init__(registry, worker_id, poll_interval)
        self._pool = pool
        self._owns_pool = pool is None
        self._user_agents = user_agent_rotation or USER_AGENTS
        self._ua_index = worker_id % len(self._user_agents)

    def _next_user_agent(self) -> str:
        ua = self._user_agents[self._ua_index % len(self._user_agents)]
        self._ua_index += 1
        return ua

    async def _get_pool(self) -> asyncpg.Pool:
        if self._pool is not None:
            return self._pool
        self._pool = await asyncpg.create_pool(_news_db_url(), min_size=1, max_size=4)
        return self._pool

    async def _close_pool(self) -> None:
        if self._pool and self._owns_pool:
            await self._pool.close()
            self._pool = None

    async def run_once(self) -> bool:
        pool = await self._get_pool()
        async with pool.acquire() as conn:
            row = await conn.fetchrow(
                """
                WITH job AS (
                    SELECT id, source_id, code, url
                    FROM news.site_scrape_urls
                    WHERE status = 'pending'
                    ORDER BY created_at
                    FOR UPDATE SKIP LOCKED
                    LIMIT 1
                )
                UPDATE news.site_scrape_urls AS t
                SET status = 'scraping', scrape_started_at = NOW()
                FROM job
                WHERE t.id = job.id
                RETURNING job.id, job.url, job.source_id, job.code
                """
            )
            if not row:
                return False

            job_id = row["id"]
            url = row["url"]
            domain = _extract_domain(url)
            semaphore = _get_domain_semaphore(domain)

            async with semaphore:
                timeout = aiohttp.ClientTimeout(total=self.timeout_seconds)
                headers = {"User-Agent": self._next_user_agent()}
                try:
                    async with aiohttp.ClientSession(timeout=timeout) as session:
                        async with session.get(url, headers=headers) as response:
                            # Stream response and enforce size limit
                            chunks = []
                            total_size = 0
                            async for chunk in response.content.iter_chunked(8192):
                                total_size += len(chunk)
                                if total_size > self.max_response_size:
                                    raise ValueError(f"Response exceeds max size: {self.max_response_size} bytes")
                                chunks.append(chunk)

                            # Decode to text
                            html = b"".join(chunks).decode("utf-8", errors="replace")
                            meta = {
                                "status_code": response.status,
                                "content_type": response.headers.get("Content-Type"),
                                "content_length": len(html),
                            }
                            if response.status >= 400:
                                raise aiohttp.ClientResponseError(
                                    request_info=response.request_info,
                                    history=response.history,
                                    status=response.status,
                                    message=f"HTTP {response.status}",
                                )
                except Exception as e:
                    err_msg = str(e)[:1000]
                    await conn.execute(
                        """
                        UPDATE news.site_scrape_urls
                        SET status = 'error', error_scraped = $2, last_error_at = NOW(), retry_count = retry_count + 1
                        WHERE id = $1
                        """,
                        job_id,
                        err_msg,
                    )
                    logger.warning("scrape_failed", url=url, error=str(e))
                    return True  # we processed (failed) one job

                await conn.execute(
                    """
                    INSERT INTO news.raw_scrapes (
                        site_scrape_url_id, scraped, status, scraped_at, scrape_engine_version, meta
                    ) VALUES ($1, $2, 'pending', NOW(), 'v2', $3::jsonb)
                    """,
                    job_id,
                    html,
                    json.dumps(meta),
                )
                await conn.execute(
                    """
                    UPDATE news.site_scrape_urls
                    SET status = 'scraped', scraped_at = NOW()
                    WHERE id = $1
                    """,
                    job_id,
                )
        return True

    async def process(self, input: EngineInput) -> EngineOutput:
        had = await self.run_once()
        return EngineOutput(
            request_id=input.request_id,
            result={"scraped": had},
            success=True,
        )


def _main() -> None:
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    )
    parser = argparse.ArgumentParser(description="ScrapeWorker: fetch HTML for pending URLs")
    parser.add_argument("--once", action="store_true", help="Run once and exit")
    parser.add_argument("--workers", type=int, default=1, help="Worker ID (for multi-process)")
    parser.add_argument("--interval", type=float, default=1.0, help="Poll interval in seconds")
    args = parser.parse_args()

    async def run() -> None:
        engine = ScrapeWorker(worker_id=args.workers, poll_interval=args.interval)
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
