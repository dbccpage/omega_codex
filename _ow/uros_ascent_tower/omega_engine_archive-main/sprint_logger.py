"""
--- yaml
title: sprint_logger
file_name: sprint_logger.py
file_location: ~/anomalon/anomalon_kernel/memory/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path
from typing import Final

import structlog

from anomalon_kernel.infrastructure.persistence.blob_store import BlobMetadata, BlobRecord, BlobStore

logger: Final = structlog.get_logger(__name__)

_DIAMOND_PRESS_DIR: Final[str] = "diamond_press"
_LEDGER_FILENAME: Final[str] = "diamond_pattern.md"


class SprintLogger:
    """Dual-write logger: BlobStore (CAS) + sprint-scoped Markdown files.

    Parameters
    ----------
    blob_store:
        The content-addressed store for immutable blobs.
    sprints_root:
        Absolute or workspace-relative path to ``anomalon_kernel/.sprints``.
    workspace_root:
        Repository root.  Used to resolve ``sprints_root`` if relative.
    """

    __slots__ = ("_store", "_sprints_root")

    def __init__(
        self,
        blob_store: BlobStore,
        sprints_root: str = "anomalon_kernel/.sprints",
        workspace_root: Path | None = None,
    ) -> None:
        self._store = blob_store
        base = workspace_root or Path.cwd()
        resolved = Path(sprints_root)
        if not resolved.is_absolute():
            resolved = base / resolved
        self._sprints_root = resolved

    @property
    def blob_store(self) -> BlobStore:
        """Return the underlying BlobStore."""
        return self._store

    # ------------------------------------------------------------------
    # Public API
    # ------------------------------------------------------------------

    def log(
        self,
        content: str,
        *,
        actor: str,
        sprint: str,
        summary: str,
        blob_type: str = "thought",
        tags: tuple[str, ...] = (),
    ) -> BlobRecord:
        """Write content to BlobStore and append to sprint logs.

        Parameters
        ----------
        content:
            The full text of the thought / draft / critique / code.
        actor:
            Agent or role name (e.g. ``"jester"``, ``"cartographer"``).
        sprint:
            Sprint identifier (e.g. ``"143"``).
        summary:
            One-line human-readable summary for the ledger.
        blob_type:
            Classification of the blob (default ``"thought"``).
        tags:
            Optional tags for filtering.

        Returns
        -------
        BlobRecord
            Record including the SHA-256 hash and blob path.
        """
        metadata = BlobMetadata(
            actor=actor,
            sprint=sprint,
            blob_type=blob_type,
            tags=tags,
        )
        record = self._store.write_blob(content, metadata)

        timestamp = _iso_now()
        ledger_line = f"[{timestamp}] [{actor}] [{summary}] -> [{record.sha256}]\n"

        # 1. Append to per-actor log (include content so human log is self-contained)
        actor_path = self._actor_log_path(sprint, actor)
        _safe_append(
            actor_path,
            _render_actor_entry(timestamp, summary, record, content),
        )

        # 2. Append to unified ledger
        ledger_path = self._ledger_path(sprint)
        _safe_append(ledger_path, ledger_line)

        logger.info(
            "sprint_log_written",
            actor=actor,
            sprint=sprint,
            sha256=record.sha256,
            summary=summary,
            already_existed=record.already_existed,
        )

        return record

    # ------------------------------------------------------------------
    # Path helpers
    # ------------------------------------------------------------------

    def _diamond_press_dir(self, sprint: str) -> Path:
        return self._sprints_root / sprint / _DIAMOND_PRESS_DIR

    def _actor_log_path(self, sprint: str, actor: str) -> Path:
        return self._diamond_press_dir(sprint) / f"{actor}.md"

    def _ledger_path(self, sprint: str) -> Path:
        return self._diamond_press_dir(sprint) / _LEDGER_FILENAME


# ======================================================================
# Module-level helpers
# ======================================================================


def _iso_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _render_actor_entry(
    timestamp: str,
    summary: str,
    record: BlobRecord,
    content: str,
) -> str:
    """Render a per-actor log entry with content so the human log is self-contained."""
    return (
        f"\n---\n"
        f"**{timestamp}** | `{record.sha256[:12]}…`\n\n"
        f"> {summary}\n\n"
        f"Blob: `{record.path}`  \n"
        f"Size: {record.size_bytes} bytes  \n"
        f"New: {not record.already_existed}\n\n"
        f"```text\n{content}\n```\n"
    )


def _safe_append(path: Path, text: str) -> None:
    """Append *text* to *path*, creating parent directories as needed.

    Failures are logged but never propagated (fire-and-forget pattern
    matching the EventSpine contract).
    """
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with open(path, "a", encoding="utf-8") as fh:
            fh.write(text)
    except Exception:
        logger.error(
            "sprint_log_append_failed",
            path=str(path),
            exc_info=True,
        )
