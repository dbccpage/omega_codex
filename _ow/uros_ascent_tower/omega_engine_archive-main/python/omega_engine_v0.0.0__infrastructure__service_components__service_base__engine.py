"""
--- yaml
title: engine
file_name: engine.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/service_base/engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Abstract base class for pipeline engines.

Engines are thin wrappers that:
1. Manage job state (pending → processing → done/error)
2. Use FOR UPDATE SKIP LOCKED for distributed locking
3. Handle retries with exponential backoff
4. Call domain-specific processing logic

Example usage:
    class ScraperEngine(Engine):
        table_name = "news.site_scrape_urls"
        pending_status = "pending"
        processing_status = "scraping"
        done_status = "scraped"

        async def acquire_query(self) -> str:
            return '''...'''

        async def process_job(self, conn, row):
            # Fetch HTML
            self._html = await fetch(row["url"])

        async def mark_success(self, conn, row):
            # Write to raw_scrapes, update status
            ...
"""

import asyncio
import logging
from abc import ABC, abstractmethod
from dataclasses import dataclass
from datetime import datetime
from typing import Any, ClassVar

import asyncpg

logger = logging.getLogger(__name__)


@dataclass
class EngineConfig:
    """Configuration for an engine instance."""

    name: str
    table_name: str
    id_column: str = "id"
    status_column: str = "status"
    pending_status: str = "pending"
    processing_status: str = "processing"
    done_status: str = "done"
    error_status: str = "error"
    max_retries: int = 3
    poll_interval: float = 1.0
    batch_size: int = 1


class Engine(ABC):
    """
    Abstract base class for all pipeline engines.

    Subclasses must implement:
    - acquire_query(): SQL to acquire and lock a job
    - process_job(conn, row): Domain-specific processing
    - mark_success(conn, row): Write outputs and update status

    The base class handles:
    - Worker loop with polling
    - Error handling and retry logic
    - Status transitions
    - Logging and metrics
    """

    # Override these in subclasses
    table_name: ClassVar[str] = ""
    id_column: ClassVar[str] = "id"
    status_column: ClassVar[str] = "status"
    pending_status: ClassVar[str] = "pending"
    processing_status: ClassVar[str] = "processing"
    done_status: ClassVar[str] = "done"
    error_status: ClassVar[str] = "error"
    max_retries: ClassVar[int] = 3

    def __init__(
        self,
        pool: asyncpg.Pool,
        worker_id: int = 0,
        poll_interval: float = 1.0,
    ):
        """
        Initialize engine with database pool.

        Args:
            pool: asyncpg connection pool
            worker_id: Unique identifier for this worker instance
            poll_interval: Seconds between poll attempts when idle
        """
        self.pool = pool
        self.worker_id = worker_id
        self.poll_interval = poll_interval
        self._running = False
        self._jobs_processed = 0
        self._jobs_succeeded = 0
        self._jobs_failed = 0
        # Build mark_failure SQL once from class config (RULE-006, DB-ISOLATION: no per-call f-string).
        self._mark_failure_sql = (
            "UPDATE {table_name} SET {status_column} = $2, error_message = $3, "
            "last_error_at = NOW(), retry_count = COALESCE(retry_count, 0) + 1 "
            "WHERE {id_column} = $1"
        ).format(
            table_name=self.table_name,
            status_column=self.status_column,
            id_column=self.id_column,
        )

    @property
    def name(self) -> str:
        """Engine name for logging."""
        return f"{self.__class__.__name__}[{self.worker_id}]"

    @abstractmethod
    async def acquire_query(self) -> str:
        """
        Return SQL to acquire one job using FOR UPDATE SKIP LOCKED.

        The query should:
        1. Select a pending job
        2. Lock it with FOR UPDATE SKIP LOCKED
        3. Update status to processing
        4. Return the job row

        Example:
            WITH job AS (
                SELECT id, url FROM news.site_scrape_urls
                WHERE status = 'pending'
                ORDER BY created_at
                FOR UPDATE SKIP LOCKED LIMIT 1
            )
            UPDATE news.site_scrape_urls AS s
            SET status = 'scraping', scrape_started_at = NOW()
            FROM job WHERE s.id = job.id
            RETURNING job.id, job.url;
        """

    @abstractmethod
    async def process_job(self, conn: asyncpg.Connection, row: asyncpg.Record) -> None:
        """
        Process a single job. Store results in instance attributes.

        Args:
            conn: Database connection (within transaction)
            row: Job row from acquire_query

        Raises:
            Exception: Any error will trigger mark_failure
        """

    @abstractmethod
    async def mark_success(self, conn: asyncpg.Connection, row: asyncpg.Record) -> None:
        """
        Mark job as successful and write outputs.

        This runs in the same transaction as process_job.
        Should update the job status to done_status and write
        any output records to downstream tables.

        Args:
            conn: Database connection (within transaction)
            row: Job row from acquire_query
        """

    async def mark_failure(
        self,
        conn: asyncpg.Connection,
        row: asyncpg.Record,
        error_msg: str,
    ) -> None:
        """
        Mark job as failed with error message.

        Default implementation updates status and increments retry_count.
        Override if table schema differs.

        Args:
            conn: Database connection
            row: Job row
            error_msg: Error message to store
        """
        job_id = row[self.id_column]
        await conn.execute(
            self._mark_failure_sql,
            job_id,
            self.error_status,
            error_msg[:1000],  # Truncate long errors
        )

    async def acquire_job(self, conn: asyncpg.Connection) -> asyncpg.Record | None:
        """
        Acquire a single job from the queue.

        Returns:
            Job row if available, None otherwise
        """
        query = await self.acquire_query()
        return await conn.fetchrow(query)

    async def run_once(self) -> bool:
        """
        Process a single job if available.

        Returns:
            True if a job was processed, False if queue was empty
        """
        async with self.pool.acquire() as conn:
            row = await self.acquire_job(conn)

        if not row:
            return False

        job_id = row[self.id_column]
        start_time = datetime.now()

        try:
            async with self.pool.acquire() as conn:
                async with conn.transaction():
                    await self.process_job(conn, row)
                    await self.mark_success(conn, row)

            elapsed_ms = (datetime.now() - start_time).total_seconds() * 1000
            self._jobs_processed += 1
            self._jobs_succeeded += 1
            logger.info(f"{self.name} processed job {job_id} in {elapsed_ms:.1f}ms")
            return True

        except Exception as e:
            elapsed_ms = (datetime.now() - start_time).total_seconds() * 1000
            self._jobs_processed += 1
            self._jobs_failed += 1
            logger.error(f"{self.name} failed job {job_id} after {elapsed_ms:.1f}ms: {e}")

            async with self.pool.acquire() as conn:
                await self.mark_failure(conn, row, str(e))

            return True

    async def run_forever(self) -> None:
        """
        Run the engine in a continuous loop.

        Polls for jobs, processes them, and sleeps when idle.
        Call stop() to terminate gracefully.
        """
        self._running = True
        logger.info(f"{self.name} starting worker loop")

        while self._running:
            try:
                had_job = await self.run_once()
                if not had_job:
                    await asyncio.sleep(self.poll_interval)
            except asyncio.CancelledError:
                logger.info(f"{self.name} received cancellation")
                break
            except Exception as e:
                logger.exception(f"{self.name} unexpected error: {e}")
                await asyncio.sleep(self.poll_interval)

        logger.info(
            f"{self.name} stopped. "
            f"Processed: {self._jobs_processed}, "
            f"Succeeded: {self._jobs_succeeded}, "
            f"Failed: {self._jobs_failed}"
        )

    def stop(self) -> None:
        """Signal the worker loop to stop gracefully."""
        self._running = False

    def get_metrics(self) -> dict[str, Any]:
        """Return engine metrics for monitoring."""
        return {
            "name": self.name,
            "table": self.table_name,
            "jobs_processed": self._jobs_processed,
            "jobs_succeeded": self._jobs_succeeded,
            "jobs_failed": self._jobs_failed,
            "success_rate": (self._jobs_succeeded / self._jobs_processed if self._jobs_processed > 0 else 0.0),
        }
