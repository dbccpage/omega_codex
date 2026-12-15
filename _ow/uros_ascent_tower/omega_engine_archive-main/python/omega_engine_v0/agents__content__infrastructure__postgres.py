"""
--- yaml
title: postgres
file_name: postgres.py
file_location: ~/anomalon/anomalon_kernel/agents/content/infrastructure/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
PostgreSQL repository for Content Factory.

Handles all database operations for content pipeline.
Uses the 'content' database with 'aletheia' schema.

STORY-027-02: Repository implementation for content handlers.
"""

import os
from datetime import datetime
from typing import Any
from uuid import UUID, uuid4

import asyncpg
import structlog

from ..domain.content_item import ContentItem, ContentOutput
from ..domain.value_objects import (
    BiasCheckResult,
    ContentStatus,
    LaTeXValidationResult,
    OutputFormat,
    PublicationResult,
    PublishTarget,
    SourceType,
)

logger = structlog.get_logger()

# Content database connection (separate from sdlc)
CONTENT_DB_HOST = os.getenv("PG_HOST", "localhost")
CONTENT_DB_PORT = int(os.getenv("PG_PORT", "5432"))
CONTENT_DB_NAME = os.getenv("CONTENT_DB", "content")
CONTENT_DB_USER = os.getenv("PG_USER", "postgres")
CONTENT_DB_PASSWORD = os.getenv("PG_PASSWORD", "password")

_content_pool: asyncpg.Pool | None = None


async def get_content_pool() -> asyncpg.Pool | None:
    """Get or create connection pool for content database.

    Returns:
        Connection pool or None if connection fails
    """
    global _content_pool

    if _content_pool is not None:
        return _content_pool

    try:
        _content_pool = await asyncpg.create_pool(
            host=CONTENT_DB_HOST,
            port=CONTENT_DB_PORT,
            database=CONTENT_DB_NAME,
            user=CONTENT_DB_USER,
            password=CONTENT_DB_PASSWORD,
            min_size=2,
            max_size=10,
        )
        logger.info("Content database pool created", database=CONTENT_DB_NAME)
        return _content_pool
    except Exception as e:
        logger.error("Failed to connect to content database", error=str(e))
        return None


class ContentRepository:
    """Repository for content item persistence."""

    def __init__(self, conn: asyncpg.Connection):
        """Initialize with database connection.

        Args:
            conn: asyncpg connection
        """
        self._conn = conn

    async def create_content_item(
        self,
        source_path: str,
        source_type: str,
        title: str,
        metadata: dict | None = None,
    ) -> ContentItem:
        """Create a new content item.

        Args:
            source_path: Path to source content
            source_type: Type of source (triangles, sadc, etc.)
            title: Content title
            metadata: Optional metadata

        Returns:
            Created ContentItem
        """
        content_id = uuid4()
        now = datetime.now()

        await self._conn.execute(
            """
            INSERT INTO aletheia.content_items
                (content_id, source_path, source_type, title, status, metadata, created_at, updated_at)
            VALUES ($1, $2, $3, $4, $5, $6, $7, $8)
            """,
            content_id,
            source_path,
            source_type,
            title,
            ContentStatus.CREATED.value,
            metadata or {},
            now,
            now,
        )

        return ContentItem(
            content_id=content_id,
            source_path=source_path,
            source_type=SourceType(source_type),
            title=title,
            status=ContentStatus.CREATED,
            metadata=metadata or {},
            outputs=(),
            created_at=now,
            updated_at=now,
        )

    async def get_content_item(self, content_id: UUID) -> ContentItem | None:
        """Get content item by ID.

        Args:
            content_id: Content item ID

        Returns:
            ContentItem or None if not found
        """
        row = await self._conn.fetchrow(
            """
            SELECT content_id, source_path, source_type, title, status,
                   metadata, created_at, updated_at
            FROM aletheia.content_items
            WHERE content_id = $1
            """,
            content_id,
        )

        if row is None:
            return None

        # Get outputs
        output_rows = await self._conn.fetch(
            """
            SELECT output_id, format, content, created_at
            FROM aletheia.content_outputs
            WHERE content_id = $1
            ORDER BY created_at
            """,
            content_id,
        )

        outputs = tuple(
            ContentOutput(
                output_id=r["output_id"],
                format=OutputFormat(r["format"]),
                content=r["content"],
                created_at=r["created_at"],
            )
            for r in output_rows
        )

        return ContentItem(
            content_id=row["content_id"],
            source_path=row["source_path"],
            source_type=SourceType(row["source_type"]),
            title=row["title"],
            status=ContentStatus(row["status"]),
            metadata=row["metadata"] or {},
            outputs=outputs,
            created_at=row["created_at"],
            updated_at=row["updated_at"],
        )

    async def update_status(self, content_id: UUID, status: ContentStatus) -> bool:
        """Update content item status.

        Args:
            content_id: Content item ID
            status: New status

        Returns:
            True if updated, False if not found
        """
        result = await self._conn.execute(
            """
            UPDATE aletheia.content_items
            SET status = $1, updated_at = $2
            WHERE content_id = $3
            """,
            status.value,
            datetime.now(),
            content_id,
        )
        return result == "UPDATE 1"

    async def save_bias_check(
        self,
        content_id: UUID,
        passed: bool,
        score: float,
        findings: list[str],
    ) -> BiasCheckResult:
        """Save bias check result.

        Args:
            content_id: Content item ID
            passed: Whether content passed
            score: Bias score
            findings: List of findings

        Returns:
            BiasCheckResult
        """
        now = datetime.now()

        await self._conn.execute(
            """
            INSERT INTO aletheia.bias_checks
                (check_id, content_id, passed, score, findings, checked_at)
            VALUES ($1, $2, $3, $4, $5, $6)
            """,
            uuid4(),
            content_id,
            passed,
            score,
            findings,
            now,
        )

        return BiasCheckResult(
            passed=passed,
            score=score,
            findings=findings,
            checked_at=now,
        )

    async def save_latex_validation(
        self,
        content_id: UUID,
        valid: bool,
        errors: list[str],
        blocks_checked: int,
    ) -> LaTeXValidationResult:
        """Save LaTeX validation result.

        Args:
            content_id: Content item ID
            valid: Whether LaTeX is valid
            errors: List of errors
            blocks_checked: Number of blocks checked

        Returns:
            LaTeXValidationResult
        """
        now = datetime.now()

        await self._conn.execute(
            """
            INSERT INTO aletheia.latex_validations
                (validation_id, content_id, valid, errors, blocks_checked, validated_at)
            VALUES ($1, $2, $3, $4, $5, $6)
            """,
            uuid4(),
            content_id,
            valid,
            errors,
            blocks_checked,
            now,
        )

        return LaTeXValidationResult(
            valid=valid,
            errors=errors,
            blocks_checked=blocks_checked,
            validated_at=now,
        )

    async def save_publication(
        self,
        content_id: UUID,
        output_id: UUID,
        target: str,
        success: bool,
        url: str | None = None,
        error: str | None = None,
    ) -> PublicationResult:
        """Save publication result.

        Args:
            content_id: Content item ID
            output_id: Output ID being published
            target: Publishing target
            success: Whether publication succeeded
            url: Published URL (if successful)
            error: Error message (if failed)

        Returns:
            PublicationResult
        """
        now = datetime.now()

        await self._conn.execute(
            """
            INSERT INTO aletheia.publications
                (publication_id, content_id, output_id, target, success, url, error, published_at)
            VALUES ($1, $2, $3, $4, $5, $6, $7, $8)
            """,
            uuid4(),
            content_id,
            output_id,
            target,
            success,
            url,
            error,
            now,
        )

        return PublicationResult(
            success=success,
            target=PublishTarget(target),
            url=url,
            error=error,
            published_at=now,
        )

    async def get_content_status_detail(self, content_id: UUID) -> dict[str, Any] | None:
        """Get detailed content status including all pipeline data.

        Args:
            content_id: Content item ID

        Returns:
            Detailed status dict or None if not found
        """
        item = await self.get_content_item(content_id)
        if item is None:
            return None

        # Get bias checks
        bias_rows = await self._conn.fetch(
            """
            SELECT passed, score, findings, checked_at
            FROM aletheia.bias_checks
            WHERE content_id = $1
            ORDER BY checked_at DESC
            """,
            content_id,
        )

        # Get LaTeX validations
        latex_rows = await self._conn.fetch(
            """
            SELECT valid, errors, blocks_checked, validated_at
            FROM aletheia.latex_validations
            WHERE content_id = $1
            ORDER BY validated_at DESC
            """,
            content_id,
        )

        # Get publications
        pub_rows = await self._conn.fetch(
            """
            SELECT target, success, url, error, published_at
            FROM aletheia.publications
            WHERE content_id = $1
            ORDER BY published_at DESC
            """,
            content_id,
        )

        return {
            "content_item": item.to_dict(),
            "bias_checks": [
                {
                    "passed": r["passed"],
                    "score": r["score"],
                    "findings": r["findings"],
                    "checked_at": r["checked_at"].isoformat(),
                }
                for r in bias_rows
            ],
            "latex_validations": [
                {
                    "valid": r["valid"],
                    "errors": r["errors"],
                    "blocks_checked": r["blocks_checked"],
                    "validated_at": r["validated_at"].isoformat(),
                }
                for r in latex_rows
            ],
            "publications": [
                {
                    "target": r["target"],
                    "success": r["success"],
                    "url": r["url"],
                    "error": r["error"],
                    "published_at": r["published_at"].isoformat(),
                }
                for r in pub_rows
            ],
        }
