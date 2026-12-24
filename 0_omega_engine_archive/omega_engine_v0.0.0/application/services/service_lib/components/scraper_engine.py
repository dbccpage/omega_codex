"""
--- yaml
title: scraper_engine
file_name: scraper_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/scraper_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Scraper Engine - Fetches HTML from pending URLs.

Uses aiohttp for async HTTP fetching. Does NOT parse HTML -
that's the text_extractor's job.

Status transitions:
    pending → scraping → scraped | error
"""

import asyncio
import json
import logging
from typing import ClassVar

import aiohttp
import asyncpg

from anomalon_kernel.application.services.service_lib.service_base.engine import Engine

logger = logging.getLogger(__name__)


# Per-domain rate limiting semaphores
# These are process-local (not cross-process)
DOMAIN_SEMAPHORES: dict[str, asyncio.Semaphore] = {}
DEFAULT_CONCURRENT_PER_DOMAIN = 5

# Domain-specific limits (politeness)
DOMAIN_LIMITS: dict[str, int] = {
    "cnn.com": 5,
    "nytimes.com": 2,
    "bbc.com": 5,
    "reuters.com": 5,
    "washingtonpost.com": 3,
}


def get_domain_semaphore(domain: str) -> asyncio.Semaphore:
    """Get or create a semaphore for a domain."""
    if domain not in DOMAIN_SEMAPHORES:
        limit = DOMAIN_LIMITS.get(domain, DEFAULT_CONCURRENT_PER_DOMAIN)
        DOMAIN_SEMAPHORES[domain] = asyncio.Semaphore(limit)
    return DOMAIN_SEMAPHORES[domain]


def extract_domain(url: str) -> str:
    """Extract domain from URL for rate limiting."""
    try:
        from urllib.parse import urlparse

        parsed = urlparse(url)
        netloc = parsed.netloc.lower()
        return netloc if netloc else "unknown"
    except Exception:
        return "unknown"


class ScraperEngine(Engine):
    """
    Fetches HTML via aiohttp. Does NOT parse - that's text_extractor's job.

    Input: news.site_scrape_urls WHERE status='pending'
    Output: news.raw_scrapes with raw HTML
    """

    table_name: ClassVar[str] = "news.site_scrape_urls"
    id_column: ClassVar[str] = "id"
    status_column: ClassVar[str] = "status"
    pending_status: ClassVar[str] = "pending"
    processing_status: ClassVar[str] = "scraping"
    done_status: ClassVar[str] = "scraped"
    error_status: ClassVar[str] = "error"

    # HTTP settings
    timeout_seconds: int = 30
    max_response_size: int = 10 * 1024 * 1024  # 10 MB

    def __init__(
        self,
        pool: asyncpg.Pool,
        worker_id: int = 0,
        poll_interval: float = 1.0,
        user_agent: str | None = None,
    ):
        """
        Initialize scraper engine.

        Args:
            pool: asyncpg connection pool
            worker_id: Worker instance ID
            poll_interval: Polling interval when idle
            user_agent: Custom User-Agent header
        """
        super().__init__(pool, worker_id, poll_interval)
        self.user_agent = user_agent or ("Mozilla/5.0 (compatible; NewsPipelineBot/1.0; +https://anomalon.ai/bot)")
        self._html: str | None = None
        self._meta: dict | None = None

    async def acquire_query(self) -> str:
        """
        Acquire one pending URL with FOR UPDATE SKIP LOCKED.

        Returns:
            SQL query string
        """
        return """
            WITH job AS (
                SELECT id, url, source_id, code
                FROM news.site_scrape_urls
                WHERE status = 'pending'
                ORDER BY created_at
                FOR UPDATE SKIP LOCKED
                LIMIT 1
            )
            UPDATE news.site_scrape_urls AS s
            SET status = 'scraping',
                scrape_started_at = NOW()
            FROM job
            WHERE s.id = job.id
            RETURNING job.id, job.url, job.source_id, job.code
        """

    async def process_job(self, conn: asyncpg.Connection, row: asyncpg.Record) -> None:
        """
        Fetch HTML for the URL.

        Args:
            conn: Database connection
            row: Job row with id, url, source_id, code
        """
        url = row["url"]
        domain = extract_domain(url)
        semaphore = get_domain_semaphore(domain)

        async with semaphore:
            timeout = aiohttp.ClientTimeout(total=self.timeout_seconds)
            headers = {"User-Agent": self.user_agent}

            async with aiohttp.ClientSession(timeout=timeout) as session:
                async with session.get(url, headers=headers) as response:
                    # Check response size
                    content_length = response.headers.get("Content-Length")
                    if content_length and int(content_length) > self.max_response_size:
                        raise ValueError(f"Response too large: {content_length} bytes")

                    self._html = await response.text()
                    self._meta = {
                        "status_code": response.status,
                        "content_type": response.headers.get("Content-Type"),
                        "content_length": len(self._html),
                        "headers": dict(response.headers),
                    }

                    if response.status >= 400:
                        raise aiohttp.ClientResponseError(
                            request_info=response.request_info,
                            history=response.history,
                            status=response.status,
                            message=f"HTTP {response.status}",
                        )

    async def mark_success(self, conn: asyncpg.Connection, row: asyncpg.Record) -> None:
        """
        Write raw HTML to raw_scrapes and update status to scraped.

        Args:
            conn: Database connection
            row: Job row
        """
        job_id = row["id"]

        # Insert into raw_scrapes
        await conn.execute(
            """
            INSERT INTO news.raw_scrapes (
                site_scrape_url_id,
                scraped,
                status,
                scraped_at,
                scrape_engine_version,
                meta
            ) VALUES ($1, $2, 'pending', NOW(), 'v1', $3::jsonb)
            """,
            job_id,
            self._html,
            json.dumps(self._meta),
        )

        # Update site_scrape_urls status
        await conn.execute(
            """
            UPDATE news.site_scrape_urls
            SET status = 'scraped',
                scraped_at = NOW()
            WHERE id = $1
            """,
            job_id,
        )

    async def mark_failure(
        self,
        conn: asyncpg.Connection,
        row: asyncpg.Record,
        error_msg: str,
    ) -> None:
        """
        Mark URL as failed with error message.

        Args:
            conn: Database connection
            row: Job row
            error_msg: Error message
        """
        job_id = row["id"]
        await conn.execute(
            """
            UPDATE news.site_scrape_urls
            SET status = 'error',
                error_scraped = $2,
                last_error_at = NOW(),
                retry_count = retry_count + 1
            WHERE id = $1
            """,
            job_id,
            error_msg[:1000],
        )
