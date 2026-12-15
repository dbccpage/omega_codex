"""
--- yaml
title: blob_store
file_name: blob_store.py
file_location: ~/anomalon/anomalon_kernel/memory/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import hashlib
import json
import os
import tempfile
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Final, Mapping, Optional

import structlog

logger: Final = structlog.get_logger(__name__)

_DEFAULT_BLOB_ROOT: Final[str] = ".anomalon/memory/blobs"


@dataclass(frozen=True)
class BlobMetadata:
    """Immutable metadata attached to a blob at write time."""

    actor: str
    sprint: str
    blob_type: str = "thought"
    tags: tuple[str, ...] = ()
    extra: Mapping[str, str] = field(default_factory=dict)


@dataclass(frozen=True)
class BlobRecord:
    """Result of a successful blob write."""

    sha256: str
    path: Path
    size_bytes: int
    created_at: str
    already_existed: bool


class BlobStore:
    """Content-addressed, immutable blob store.

    Parameters
    ----------
    root_dir:
        Directory under which blobs are stored.  Created on first write.
    workspace_root:
        Repository root.  ``root_dir`` is resolved relative to this if
        it is not already absolute.
    """

    __slots__ = ("_root",)

    def __init__(
        self,
        root_dir: str = _DEFAULT_BLOB_ROOT,
        workspace_root: Path | None = None,
    ) -> None:
        base = workspace_root or Path.cwd()
        resolved = Path(root_dir)
        if not resolved.is_absolute():
            resolved = base / resolved
        self._root = resolved

    @property
    def root(self) -> Path:
        """Return the absolute blob root directory."""
        return self._root

    # ------------------------------------------------------------------
    # Public API
    # ------------------------------------------------------------------

    def write_blob(
        self,
        content: str,
        metadata: BlobMetadata,
    ) -> BlobRecord:
        """Write *content* to the blob store.

        Returns a ``BlobRecord`` with the SHA-256 hash, path, and size.
        If the blob already exists (same hash), the write is skipped and
        ``already_existed`` is ``True``.
        """
        content_bytes = content.encode("utf-8")
        sha = hashlib.sha256(content_bytes).hexdigest()

        blob_dir = self._shard_dir(sha)
        blob_path = blob_dir / f"{sha}.md"

        if blob_path.exists():
            logger.debug(
                "blob_already_exists",
                sha256=sha,
                path=str(blob_path),
            )
            return BlobRecord(
                sha256=sha,
                path=blob_path,
                size_bytes=blob_path.stat().st_size,
                created_at=_iso_now(),
                already_existed=True,
            )

        blob_dir.mkdir(parents=True, exist_ok=True)

        # Build the full blob document: metadata header + content body.
        document = _render_blob_document(content, metadata, sha)
        doc_bytes = document.encode("utf-8")

        # Atomic write: temp → fsync → replace.
        _atomic_write(blob_path, doc_bytes)

        logger.info(
            "blob_written",
            sha256=sha,
            size_bytes=len(doc_bytes),
            actor=metadata.actor,
            sprint=metadata.sprint,
            blob_type=metadata.blob_type,
        )

        return BlobRecord(
            sha256=sha,
            path=blob_path,
            size_bytes=len(doc_bytes),
            created_at=_iso_now(),
            already_existed=False,
        )

    def read_blob(self, sha256: str) -> str | None:
        """Read a blob by its SHA-256 hash.  Returns ``None`` if missing."""
        blob_path = self._shard_dir(sha256) / f"{sha256}.md"
        if not blob_path.exists():
            return None
        return blob_path.read_text(encoding="utf-8")

    def blob_exists(self, sha256: str) -> bool:
        """Check whether a blob with the given hash exists."""
        return (self._shard_dir(sha256) / f"{sha256}.md").exists()

    def blob_path(self, sha256: str) -> Path:
        """Return the expected path for a blob (may not exist yet)."""
        return self._shard_dir(sha256) / f"{sha256}.md"

    # ------------------------------------------------------------------
    # Internal helpers
    # ------------------------------------------------------------------

    def _shard_dir(self, sha256: str) -> Path:
        """Two-level sharding by first 4 hex chars: ``ab/cd/``."""
        return self._root / sha256[:2] / sha256[2:4]


# ======================================================================
# Module-level helpers (pure functions, no side effects beyond I/O)
# ======================================================================


def _iso_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _render_blob_document(
    content: str,
    metadata: BlobMetadata,
    sha256: str,
) -> str:
    """Render a blob as a Markdown document with a YAML-like front-matter."""
    meta_dict = {
        "sha256": sha256,
        "actor": metadata.actor,
        "sprint": metadata.sprint,
        "blob_type": metadata.blob_type,
        "tags": list(metadata.tags),
        "created_at": _iso_now(),
        **dict(metadata.extra),
    }
    header = json.dumps(meta_dict, indent=2, default=str)
    return f"<!-- blob-meta\n{header}\n-->\n\n{content}\n"


def _atomic_write(target: Path, data: bytes) -> None:
    """Write *data* to *target* atomically via temp + fsync + replace."""
    fd = -1
    tmp_path: Optional[str] = None
    try:
        fd, tmp_path = tempfile.mkstemp(
            dir=str(target.parent),
            suffix=".tmp",
        )
        os.write(fd, data)
        os.fsync(fd)
        os.close(fd)
        fd = -1  # Mark as closed so finally block skips it
        os.replace(tmp_path, str(target))
        tmp_path = None  # Replace succeeded; no cleanup needed
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp_path is not None:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass
