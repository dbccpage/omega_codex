"""
--- yaml
title: atomic_committer
file_name: atomic_committer.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/atomic_committer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

AtomicCommitter: write to temp, fsync file and parent dir, rename. Tier 0 durability.

Sprint 139 – STORY-139-002.
[AC-001], [AC-001.1]: parent directory fsync after rename for journaled filesystems.
"""

from __future__ import annotations

import os
import uuid
from typing import Any, Protocol, runtime_checkable

import structlog

from anomalon_kernel.application.gates.exceptions import VerificationError
from anomalon_kernel.domain.invariants.witness import Witness

logger = structlog.get_logger(__name__)


@runtime_checkable
class ILogger(Protocol):
    """Minimal logger protocol for dependency injection."""

    def info(self, event: str, **kwargs: Any) -> None: ...
    def warning(self, event: str, **kwargs: Any) -> None: ...
    def error(self, event: str, **kwargs: Any) -> None: ...


def _fsync_parent_dir(path: str, log: ILogger) -> None:
    """Fsync the parent directory so directory entry is durable (ext4/XFS)."""
    parent = os.path.dirname(os.path.abspath(path))
    if not parent or parent == path:
        return
    try:
        fd = os.open(parent, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    except OSError as e:
        log.warning(
            "parent_dir_fsync_skipped",
            path=path,
            parent=parent,
            error=str(e),
        )


def _make_immutable(path: str, log: ILogger) -> None:
    """Best-effort immutability: chattr +i on Linux, else chmod 0444."""
    try:
        import subprocess

        subprocess.run(
            ["chattr", "+i", path],
            check=True,
            capture_output=True,
            timeout=5,
        )
        return
    except (FileNotFoundError, subprocess.CalledProcessError, OSError):
        pass
    try:
        os.chmod(path, 0o444)
    except OSError as e:
        log.warning("immutability_fallback_failed", path=path, error=str(e))


def commit(
    target_path: str,
    content: bytes,
    *,
    make_immutable: bool = False,
    log: ILogger | None = None,
) -> None:
    """Atomically write content to target_path with parent-dir fsync.

    Writes to a temp file in the same directory, fsyncs the file, renames to
    target_path, then fsyncs the parent directory. On failure, the temp file
    is removed.
    """
    log = log or logger
    parent_dir = os.path.dirname(os.path.abspath(target_path))
    os.makedirs(parent_dir, exist_ok=True)
    suffix = f".tmp.{uuid.uuid4().hex}"
    temp_path = os.path.join(parent_dir, os.path.service_basename(target_path) + suffix)
    fd = None
    try:
        fd = os.open(temp_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        written = 0
        while written < len(content):
            n = os.write(fd, content[written:])
            if n == 0:
                raise OSError("os.write returned 0 bytes, no progress in atomic commit")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = None
        os.replace(temp_path, target_path)
        _fsync_parent_dir(target_path, log)
        if make_immutable:
            _make_immutable(target_path, log)
        log.info("atomic_commit_completed", target_path=target_path)
    except OSError as e:
        log.error(
            "atomic_commit_failed",
            target_path=target_path,
            temp_path=temp_path,
            error=str(e),
            exc_info=True,
        )
        if temp_path and os.path.exists(temp_path):
            try:
                os.unlink(temp_path)
            except OSError as cleanup_err:
                log.warning(
                    "atomic_commit_temp_cleanup_failed",
                    temp_path=temp_path,
                    error=str(cleanup_err),
                    exc_info=True,
                )
        raise
    finally:
        if fd is not None:
            try:
                os.close(fd)
            except OSError as close_err:
                log.warning(
                    "atomic_commit_fd_close_failed",
                    temp_path=temp_path,
                    error=str(close_err),
                    exc_info=True,
                )
            if temp_path and os.path.exists(temp_path):
                try:
                    os.unlink(temp_path)
                except OSError as cleanup_err:
                    log.warning(
                        "atomic_commit_temp_cleanup_failed",
                        temp_path=temp_path,
                        error=str(cleanup_err),
                        exc_info=True,
                    )


class AtomicCommitter:
    """Tier 0: atomic write with file + parent-dir fsync and optional immutability.

    commit() accepts Witness[bytes] (verified) or raw bytes; raises VerificationError
    when a Witness has no proofs (STORY-139-004).
    """

    def __init__(self, *, make_immutable: bool = False, log: ILogger | None = None) -> None:
        self._make_immutable = make_immutable
        self._log = log or logger

    def commit(
        self,
        target_path: str,
        artifact: Witness[bytes] | bytes,
    ) -> None:
        """Write artifact atomically to target_path. Refuses Witness with empty proofs."""
        if isinstance(artifact, Witness):
            if not artifact.verify():
                raise VerificationError("Cannot commit: Witness has no proofs")
            content = artifact.value
            if not isinstance(content, bytes):
                raise TypeError(f"Witness.value must be bytes for commit; got {type(content).__name__}")
        elif isinstance(artifact, bytes):
            content = artifact
        else:
            raise TypeError("artifact must be Witness[bytes] or bytes")
        commit(
            target_path,
            content,
            make_immutable=self._make_immutable,
            log=self._log,
        )
