"""
--- yaml
title: event_spine
file_name: event_spine.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import asyncio
import json
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import TYPE_CHECKING, Any, Optional
from uuid import uuid4

import structlog

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

from .config import DB_HOST, DB_NAME, DB_PASSWORD, DB_PORT, DB_USER

if TYPE_CHECKING:
    from anomalon_kernel.infrastructure.persistence.sprint_logger import SprintLogger

logger = structlog.get_logger(__name__)

# Module-level constants for dual-write paths (canonical: .intelligence/.knowledge/)
# NOTE: these are re-exported from config.py — the single source of truth.
from .config import EVENTS_DIR, EVENTS_FILE

# JSONL rotation constants
MAX_JSONL_BYTES = 10 * 1024 * 1024  # 10 MB
MAX_ROTATED_FILES = 5


@dataclass(frozen=True)
class SpineEvent:
    """Immutable event emitted by the Event Spine."""

    event_id: str
    occurred_at: str
    event_type: str  # invoke, complete, error
    subject_type: str  # tool, agent, etc.
    subject_id: str  # tool name, agent code, etc.
    severity: str = "INFO"
    details: dict[str, Any] = field(default_factory=dict)
    blob_hash: Optional[str] = None  # SHA-256 from BlobStore (Phase 3)

    def __post_init__(self) -> None:
        """Normalize blob_hash so it only lives on the dedicated field.

        If a blob hash is present in details under the "blob_hash" key, it is
        migrated to the blob_hash field (when that field is unset) and then
        removed from details to avoid duplicated sources of truth. When both
        are provided and conflict, the explicit blob_hash field wins.
        """
        # Work on a shallow copy to avoid mutating any caller-provided dict.
        details_copy = dict(self.details) if self.details is not None else {}

        if "blob_hash" in details_copy:
            details_blob_hash = details_copy["blob_hash"]
            current_blob_hash = self.blob_hash

            if current_blob_hash is None:
                # Adopt the value from details when the dedicated field is unset.
                current_blob_hash = details_blob_hash
            elif current_blob_hash != details_blob_hash:
                # Prefer the explicit field and log the mismatch.
                logger.warning(
                    "spine_event_blob_hash_conflict",
                    msg="SpineEvent initialized with conflicting blob_hash values",
                    field_value=current_blob_hash,
                    details_value=details_blob_hash,
                )

            # Remove the duplicate key from details and update the frozen fields.
            details_copy.pop("blob_hash", None)
            object.__setattr__(self, "details", details_copy)
            object.__setattr__(self, "blob_hash", current_blob_hash)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), default=str)


class EventSpine:
    """Triple-write event emitter: JSONL file + DB table + optional BlobStore.

    The BlobStore path is activated by calling ``attach_sprint_logger``.
    When attached, ``emit_with_blob`` writes content to the Memory Palace
    and includes the ``blob_hash`` in the event record.
    """

    # Class-level task tracking (prevents GC and captures exceptions)
    _background_tasks: set[asyncio.Task[None]] = set()

    def __init__(self, events_dir: Path, events_file: Path) -> None:
        self._events_dir = events_dir
        self._events_file = events_file
        self._events_dir.mkdir(parents=True, exist_ok=True)
        self._sprint_logger: Optional[SprintLogger] = None

    @classmethod
    def _task_done_callback(cls, task: asyncio.Task[None]) -> None:
        """Remove completed task from tracking set and log any exceptions."""
        cls._background_tasks.discard(task)
        if task.cancelled():
            return
        exc = task.exception()
        if exc:
            logger.warning("event_spine_background_task_failed", error=str(exc))

    def attach_sprint_logger(self, sprint_logger: SprintLogger) -> None:
        """Attach a SprintLogger for blob-write integration (Phase 3)."""
        self._sprint_logger = sprint_logger

    def _rotate_if_needed(self) -> None:
        """Rotate JSONL file if it exceeds MAX_JSONL_BYTES."""
        if not self._events_file.exists():
            return
        try:
            size = self._events_file.stat().st_size
        except OSError:
            return
        if size < MAX_JSONL_BYTES:
            return

        # Rotate: rename current file with timestamp
        ts = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S")
        rotated = self._events_dir / f"events.{ts}.jsonl"
        try:
            self._events_file.rename(rotated)
        except OSError as e:
            logger.warning("event_spine_rotate_failed", error=str(e))
            return

        # Prune old rotated files (keep MAX_ROTATED_FILES most recent)
        rotated_files = sorted(
            self._events_dir.glob("events.*.jsonl"),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        for old_file in rotated_files[MAX_ROTATED_FILES:]:
            try:
                old_file.unlink()
            except OSError as e:
                logger.warning("event_spine_prune_failed", file=str(old_file), error=str(e))

    def _write_jsonl(self, event: SpineEvent) -> None:
        """Append event to JSONL file (sync I/O)."""
        try:
            self._rotate_if_needed()
            with open(self._events_file, "a", encoding="utf-8") as f:
                f.write(event.to_json() + "\n")
        except Exception as e:
            logger.warning("event_spine_jsonl_write_failed", error=str(e))

    # ------------------------------------------------------------------
    # Result-based API (v1.5 Resonance: dual-write with railroad pattern)
    # ------------------------------------------------------------------

    def _append_to_jsonl(self, event: SpineEvent) -> Result[str, str]:
        """Append one JSON line to the events file.

        Creates the directory if it doesn't exist. Returns Ok(event_id)
        on success or Err(message) on failure.
        """
        try:
            self._events_dir.mkdir(parents=True, exist_ok=True)
            self._rotate_if_needed()
            with open(self._events_file, "a", encoding="utf-8") as f:
                f.write(event.to_json() + "\n")
            return Ok(event.event_id)
        except OSError as e:
            msg = f"JSONL append failed: {e}"
            logger.warning("event_spine_jsonl_append_failed", error=str(e))
            return Err(msg)

    @staticmethod
    def get_db_insert_sql(event: SpineEvent) -> tuple[str, dict[str, Any]]:
        """Return the SQL INSERT statement and parameters for sentinel.observations.

        Does not execute the query -- callers are responsible for running
        the returned SQL against a database connection.
        """
        sql = (
            "INSERT INTO sentinel.observations"
            " (observation_type, subject_type, subject_id, severity, details, blob_hash)"
            " VALUES (%(observation_type)s, %(subject_type)s, %(subject_id)s,"
            " %(severity)s, %(details)s, %(blob_hash)s)"
        )
        params: dict[str, Any] = {
            "observation_type": event.event_type,
            "subject_type": event.subject_type,
            "subject_id": event.subject_id,
            "severity": event.severity,
            "details": json.dumps(event.details, default=str),
            "blob_hash": event.blob_hash,
        }
        return sql, params

    def emit_result(self, event: SpineEvent) -> Result[str, str]:
        """Dual-write with Result return type.

        Writes to JSONL file and generates SQL for DB insert.
        Returns Ok(event_id) on successful JSONL write (the primary
        persistence path). DB SQL is generated but not executed --
        callers who need DB persistence should use get_db_insert_sql()
        separately or rely on the fire-and-forget path.
        """
        jsonl_result = self._append_to_jsonl(event)
        if isinstance(jsonl_result, Err):
            return jsonl_result
        # Also attempt the DB write (best-effort, does not affect Result)
        try:
            self._write_db(event)
        except Exception as e:
            logger.warning("event_spine_db_write_failed", error=str(e))
        return Ok(event.event_id)

    @staticmethod
    def query_events(
        event_type: str | None = None,
        since: str | None = None,
    ) -> tuple[str, dict[str, Any]]:
        """Return a SQL SELECT query for filtering events from sentinel.observations.

        Builds WHERE clauses dynamically based on provided filters.
        Returns (sql, params) tuple ready for cursor.execute().
        """
        clauses: list[str] = []
        params: dict[str, Any] = {}

        if event_type is not None:
            clauses.append("observation_type = %(event_type)s")
            params["event_type"] = event_type

        if since is not None:
            clauses.append("observed_at >= %(since)s")
            params["since"] = since

        sql = "SELECT * FROM sentinel.observations"
        if clauses:
            sql += " WHERE " + " AND ".join(clauses)
        sql += " ORDER BY observed_at DESC"

        return sql, params

    def _write_db(self, event: SpineEvent) -> None:
        """Insert event into sentinel.observations (sync I/O via psycopg)."""
        try:
            import psycopg

            conn = psycopg.connect(
                host=DB_HOST,
                port=DB_PORT,
                dbname=DB_NAME,
                user=DB_USER,
                password=DB_PASSWORD,
            )
            try:
                with conn.cursor() as cur:
                    # Phase 3: ledger stores blob_hash (reference); run migration 003 to add column
                    details_json = json.dumps(event.details, default=str)
                    cur.execute(
                        """
                        INSERT INTO sentinel.observations
                            (observation_type, subject_type, subject_id, severity, details, blob_hash)
                        VALUES (%s, %s, %s, %s, %s, %s)
                        """,
                        (
                            event.event_type,
                            event.subject_type,
                            event.subject_id,
                            event.severity,
                            details_json,
                            event.blob_hash,
                        ),
                    )
                conn.commit()
            finally:
                conn.close()
        except Exception as e:
            logger.warning("event_spine_db_write_failed", error=str(e))

    def _emit_sync(self, event: SpineEvent) -> None:
        """Synchronous dual-write (for use in executor).

        Each write is independent -- failure in one does not block the other.
        """
        try:
            self._write_jsonl(event)
        except Exception as e:
            logger.warning("event_spine_jsonl_write_failed_sync", error=str(e))
        try:
            self._write_db(event)
        except Exception as e:
            logger.warning("event_spine_db_write_failed_sync", error=str(e))

    async def emit(self, event: SpineEvent) -> None:
        """Fire-and-forget event emission.

        Runs sync I/O in a thread executor to avoid blocking the async loop.
        Failures are logged but never propagated.
        """
        loop = asyncio.get_running_loop()
        try:
            await loop.run_in_executor(None, self._emit_sync, event)
        except Exception as e:
            logger.warning("event_spine_emit_failed", error=str(e))

    def emit_fire_and_forget(self, event: SpineEvent) -> None:
        """Schedule emission as a background task. Call from async context."""
        try:
            loop = asyncio.get_running_loop()
            task = loop.create_task(self.emit(event), name="event_spine_emit")
            self._background_tasks.add(task)
            task.add_done_callback(self._task_done_callback)
        except RuntimeError:
            # No running loop -- fall back to sync
            self._emit_sync(event)

    # ------------------------------------------------------------------
    # Phase 3: Memory Palace integration
    # ------------------------------------------------------------------

    def emit_with_blob(
        self,
        event: SpineEvent,
        content: str,
        *,
        actor: str,
        sprint: str,
        summary: str,
        blob_type: str = "thought",
        tags: tuple[str, ...] = (),
    ) -> SpineEvent:
        """Write content to BlobStore, then emit the event with ``blob_hash``.

        If no ``SprintLogger`` is attached, the blob write is skipped and
        the event is emitted without a ``blob_hash`` (graceful degradation).

        Returns the (possibly enriched) event for caller inspection.
        """
        enriched_event = event
        if self._sprint_logger is not None:
            try:
                record = self._sprint_logger.log(
                    content,
                    actor=actor,
                    sprint=sprint,
                    summary=summary,
                    blob_type=blob_type,
                    tags=tags,
                )
                # Create a new event with the blob_hash set on the dedicated field only.
                enriched_details = dict(event.details)
                enriched_event = SpineEvent(
                    event_id=event.event_id,
                    occurred_at=event.occurred_at,
                    event_type=event.event_type,
                    subject_type=event.subject_type,
                    subject_id=event.subject_id,
                    severity=event.severity,
                    details=enriched_details,
                    blob_hash=record.sha256,
                )
            except Exception:
                logger.warning(
                    "event_spine_blob_write_failed",
                    exc_info=True,
                )
        else:
            logger.debug(
                "event_spine_blob_write_skipped",
                reason="No SprintLogger attached",
                event_id=event.event_id,
            )

        self._emit_sync(enriched_event)
        return enriched_event

    async def emit_with_blob_async(
        self,
        event: SpineEvent,
        content: str,
        *,
        actor: str,
        sprint: str,
        summary: str,
        blob_type: str = "thought",
        tags: tuple[str, ...] = (),
    ) -> SpineEvent:
        """Async version of ``emit_with_blob``.

        Runs the synchronous blob + dual-write in a thread executor.
        """
        loop = asyncio.get_running_loop()
        try:
            return await loop.run_in_executor(
                None,
                lambda: self.emit_with_blob(
                    event,
                    content,
                    actor=actor,
                    sprint=sprint,
                    summary=summary,
                    blob_type=blob_type,
                    tags=tags,
                ),
            )
        except Exception as e:
            logger.warning(
                "event_spine_emit_with_blob_async_failed",
                error=str(e),
                exc_info=True,
            )
            return event


# Singleton
_spine_instance: EventSpine | None = None


def get_event_spine() -> EventSpine:
    """Get the singleton EventSpine instance."""
    global _spine_instance
    if _spine_instance is None:
        from .config import EVENTS_DIR, EVENTS_FILE

        _spine_instance = EventSpine(events_dir=EVENTS_DIR, events_file=EVENTS_FILE)
    return _spine_instance


def make_event(
    event_type: str,
    subject_id: str,
    *,
    subject_type: str = "tool",
    severity: str = "INFO",
    details: dict[str, Any] | None = None,
) -> SpineEvent:
    """Convenience factory for creating SpineEvents."""
    return SpineEvent(
        event_id=str(uuid4()),
        occurred_at=datetime.now(timezone.utc).isoformat(),
        event_type=event_type,
        subject_type=subject_type,
        subject_id=subject_id,
        severity=severity,
        details=details or {},
    )
