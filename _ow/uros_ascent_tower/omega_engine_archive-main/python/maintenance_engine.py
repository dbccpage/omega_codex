"""
--- yaml
title: maintenance_engine
file_name: maintenance_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/maintenance_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Maintenance Engine - Handles error requeue, cleanup, and health monitoring.

Responsibilities:
- Requeue failed jobs with retry_count < max_retries
- Respect exponential backoff timing
- Clean up stale "processing" jobs (orphaned by crashed workers)
- Report pipeline health metrics

This engine runs periodically (not continuously) to perform maintenance.
"""

import logging
from dataclasses import dataclass
from datetime import datetime, timedelta
from typing import ClassVar

import asyncpg

logger = logging.getLogger(__name__)


@dataclass
class TableConfig:
    """Configuration for a table in the pipeline."""

    table: str
    status_column: str = "status"
    retry_column: str = "retry_count"
    error_at_column: str = "last_error_at"
    error_status: str = "error"
    pending_status: str = "pending"
    processing_status: str = "processing"


@dataclass
class RequeueResult:
    """Result of a requeue operation."""

    table: str
    requeued: int
    skipped_max_retries: int
    skipped_backoff: int


@dataclass
class PipelineHealth:
    """Pipeline health metrics."""

    table: str
    pending: int
    processing: int
    done: int
    error: int
    error_rate: float  # errors / (done + errors)


class MaintenanceEngine:
    """
    Maintenance engine for pipeline health and error recovery.

    Operations:
    - Requeue errors with exponential backoff
    - Clean up stale processing jobs
    - Report health metrics
    """

    # Default pipeline tables to maintain
    pipeline_tables: ClassVar[list[TableConfig]] = [
        TableConfig(
            table="news.site_scrape_urls",
            processing_status="scraping",
            pending_status="pending",
            error_status="error",
        ),
        TableConfig(
            table="news.raw_scrapes",
            processing_status="processing",
            pending_status="pending",
            error_status="error",
        ),
        TableConfig(
            table="news.text_blobs",
            processing_status="processing",
            pending_status="pending",
            error_status="error",
        ),
    ]

    # Retry settings
    max_retries: ClassVar[int] = 3
    backoff_multiplier_minutes: ClassVar[int] = 5  # 5 * retry_count minutes

    # Stale job settings
    stale_threshold_minutes: ClassVar[int] = 30  # Jobs processing > 30 min

    def __init__(
        self,
        pool: asyncpg.Pool,
        worker_id: int = 0,
    ):
        """
        Initialize maintenance engine.

        Args:
            pool: asyncpg connection pool
            worker_id: Worker instance ID
        """
        self.pool = pool
        self.worker_id = worker_id

    async def run_maintenance(self) -> dict[str, list[RequeueResult]]:
        """
        Run all maintenance tasks.

        Returns:
            Dict with results of each maintenance task
        """
        results = {
            "requeue": await self.requeue_all_errors(),
            "stale_cleanup": await self.cleanup_stale_jobs(),
        }
        return results

    async def requeue_all_errors(self) -> list[RequeueResult]:
        """
        Requeue errors across all pipeline tables.

        Returns:
            List of requeue results per table
        """
        results = []
        async with self.pool.acquire() as conn:
            for config in self.pipeline_tables:
                result = await self._requeue_table_errors(conn, config)
                results.append(result)

        total_requeued = sum(r.requeued for r in results)
        logger.info(f"Requeued {total_requeued} jobs across {len(results)} tables")

        return results

    async def _requeue_table_errors(self, conn: asyncpg.Connection, config: TableConfig) -> RequeueResult:
        """
        Requeue errors for a single table with exponential backoff.

        Args:
            conn: Database connection
            config: Table configuration

        Returns:
            RequeueResult with counts
        """
        # Query errors eligible for retry
        rows = await conn.fetch(
            f"""
            SELECT id, {config.retry_column}, {config.error_at_column}
            FROM {config.table}
            WHERE {config.status_column} = $1
            """,
            config.error_status,
        )

        requeued = 0
        skipped_max_retries = 0
        skipped_backoff = 0
        now = datetime.now()

        for row in rows:
            retry_count = row[config.retry_column] or 0
            last_error_at = row[config.error_at_column]

            # Check max retries
            if retry_count >= self.max_retries:
                skipped_max_retries += 1
                continue

            # Check exponential backoff
            if last_error_at:
                backoff_minutes = self.backoff_multiplier_minutes * (retry_count + 1)
                backoff_threshold = last_error_at + timedelta(minutes=backoff_minutes)
                if now < backoff_threshold:
                    skipped_backoff += 1
                    continue

            # Requeue the job
            await conn.execute(
                f"""
                UPDATE {config.table}
                SET {config.status_column} = $1
                WHERE id = $2
                """,
                config.pending_status,
                row["id"],
            )
            requeued += 1

        if requeued > 0:
            logger.info(
                f"{config.table}: requeued {requeued}, "
                f"skipped {skipped_max_retries} (max retries), "
                f"{skipped_backoff} (backoff)"
            )

        return RequeueResult(
            table=config.table,
            requeued=requeued,
            skipped_max_retries=skipped_max_retries,
            skipped_backoff=skipped_backoff,
        )

    async def cleanup_stale_jobs(self) -> list[RequeueResult]:
        """
        Reset stale "processing" jobs that may be orphaned.

        Jobs stuck in processing state for > stale_threshold_minutes
        are reset to pending for retry.

        Returns:
            List of cleanup results per table
        """
        results = []
        threshold = datetime.now() - timedelta(minutes=self.stale_threshold_minutes)

        async with self.pool.acquire() as conn:
            for config in self.pipeline_tables:
                # Find stale jobs
                # Note: This requires a timestamp column tracking when processing started
                # For site_scrape_urls it's scrape_started_at
                # For others, we may need to add a processing_started_at column

                if config.table == "news.site_scrape_urls":
                    started_at_col = "scrape_started_at"
                else:
                    # Skip tables without started_at tracking
                    continue

                result = await conn.execute(
                    f"""
                    UPDATE {config.table}
                    SET {config.status_column} = $1,
                        {config.retry_column} = {config.retry_column} + 1,
                        {config.error_at_column} = NOW()
                    WHERE {config.status_column} = $2
                      AND {started_at_col} < $3
                    """,
                    config.pending_status,
                    config.processing_status,
                    threshold,
                )

                # Parse result
                import re

                match = re.search(r"UPDATE (\d+)", result)
                cleaned = int(match.group(1)) if match else 0

                if cleaned > 0:
                    logger.warning(f"{config.table}: reset {cleaned} stale processing jobs")

                results.append(
                    RequeueResult(
                        table=config.table,
                        requeued=cleaned,
                        skipped_max_retries=0,
                        skipped_backoff=0,
                    )
                )

        return results

    async def get_pipeline_health(self) -> list[PipelineHealth]:
        """
        Get health metrics for all pipeline tables.

        Returns:
            List of health metrics per table
        """
        results = []

        async with self.pool.acquire() as conn:
            for config in self.pipeline_tables:
                row = await conn.fetchrow(
                    f"""
                    SELECT
                        COUNT(*) FILTER (WHERE {config.status_column} = 'pending') as pending,
                        COUNT(*) FILTER (WHERE {config.status_column} = '{config.processing_status}') as processing,
                        COUNT(*) FILTER (WHERE {config.status_column} = 'done') as done,
                        COUNT(*) FILTER (WHERE {config.status_column} = 'error') as error
                    FROM {config.table}
                    """
                )

                done = row["done"] or 0
                error = row["error"] or 0
                total_complete = done + error

                results.append(
                    PipelineHealth(
                        table=config.table,
                        pending=row["pending"] or 0,
                        processing=row["processing"] or 0,
                        done=done,
                        error=error,
                        error_rate=(error / total_complete) if total_complete > 0 else 0.0,
                    )
                )

        return results

    async def force_requeue(self, table: str, max_retries_override: int | None = None) -> int:
        """
        Force requeue all errors in a table (ignore backoff).

        Args:
            table: Table name
            max_retries_override: Override max retries check (None = use default)

        Returns:
            Number of jobs requeued
        """
        # Find matching config
        config = next((c for c in self.pipeline_tables if c.table == table), None)
        if config is None:
            raise ValueError(f"Unknown table: {table}")

        max_retries = max_retries_override if max_retries_override is not None else self.max_retries

        async with self.pool.acquire() as conn:
            result = await conn.execute(
                f"""
                UPDATE {config.table}
                SET {config.status_column} = $1
                WHERE {config.status_column} = $2
                  AND {config.retry_column} < $3
                """,
                config.pending_status,
                config.error_status,
                max_retries,
            )

            import re

            match = re.search(r"UPDATE (\d+)", result)
            requeued = int(match.group(1)) if match else 0

            logger.info(f"Force requeued {requeued} jobs in {table}")
            return requeued

    async def get_error_summary(self) -> dict[str, list[dict]]:
        """
        Get summary of recent errors for debugging.

        Returns:
            Dict of {table: [error_records]}
        """
        summary = {}

        async with self.pool.acquire() as conn:
            for config in self.pipeline_tables:
                # Get error column name (varies by table)
                error_col = "error_scraped" if "scrape" in config.table else "error_message"

                try:
                    rows = await conn.fetch(
                        f"""
                        SELECT id, {config.retry_column}, {config.error_at_column},
                               {error_col}
                        FROM {config.table}
                        WHERE {config.status_column} = $1
                        ORDER BY {config.error_at_column} DESC NULLS LAST
                        LIMIT 10
                        """,
                        config.error_status,
                    )

                    summary[config.table] = [
                        {
                            "id": str(row["id"]),
                            "retry_count": row[config.retry_column],
                            "last_error_at": str(row[config.error_at_column]) if row[config.error_at_column] else None,
                            "error": row[error_col][:200] if row[error_col] else None,
                        }
                        for row in rows
                    ]
                except Exception as e:
                    logger.warning(f"Error getting summary for {config.table}: {e}")
                    summary[config.table] = []

        return summary
