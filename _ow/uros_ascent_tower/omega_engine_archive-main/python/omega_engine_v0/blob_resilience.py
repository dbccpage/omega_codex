"""
--- yaml
title: blob_resilience
file_name: blob_resilience.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
BLOB Tracking Resilience Module.

Provides resilience mechanisms for BLOB1/BLOB2 tracking:
- Local file persistence for active BLOBs
- Retry logic for transient DB failures
- Graceful degradation when BLOB1 not found

This module addresses context loss scenarios where BLOB1 is submitted
in one context, the context is compacted, and BLOB2 fails to find the
matching START row.

Sprint 016D - BLOB Tracking Resilience
STORY-024-002: Added async_retry_with_backoff using asyncio.sleep()
"""

import asyncio
import json
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
from functools import wraps
from pathlib import Path
from typing import Any, Awaitable, Callable, Optional, TypeVar

import structlog

logger = structlog.get_logger()

# Default state file location (relative to project root)
DEFAULT_STATE_DIR = Path.home() / ".claude" / "state"
ACTIVE_BLOBS_FILE = "active_blobs.json"

# Retry configuration
MAX_RETRIES = 3
INITIAL_BACKOFF_MS = 100
MAX_BACKOFF_MS = 2000

T = TypeVar("T")


@dataclass
class ActiveBlob:
    """Represents an active BLOB1 awaiting its BLOB2 completion.

    STORY-034-003: Added predictions and targets fields to prevent
    degraded mode from using default p=0.5, which corrupts Brier scores.
    """

    start_client_request_id: str
    sprint_id: int
    agent_code: str
    task_code: str
    started_at: str
    evaluation_id: Optional[str] = None
    start_hash: Optional[str] = None
    # STORY-034-003: Store full predictions for accurate degraded-mode Brier scores
    predictions: Optional[dict[str, Any]] = None
    targets: Optional[dict[str, Any]] = None

    def __post_init__(self) -> None:
        """
        Validate optional prediction/target structures to catch issues early.

        Accepts both v6.1 and v6.2 prediction formats:
        - v6.1: {"p_success": 0.85}
        - v6.2: {"success_v1": {"p": 0.85, "type": "boolean", ...}}

        At least one probability source must be present for Brier score calculation.
        """
        if self.predictions is not None:
            if not isinstance(self.predictions, dict):
                raise ValueError(
                    f"ActiveBlob.predictions must be a dict when provided, got {type(self.predictions).__name__!r}"
                )
            # Accept v6.1 format (p_success) OR v6.2 format (success_v1.p)
            has_v61 = "p_success" in self.predictions
            has_v62 = (
                "success_v1" in self.predictions
                and isinstance(self.predictions.get("success_v1"), dict)
                and "p" in self.predictions["success_v1"]
            )
            if not has_v61 and not has_v62:
                raise ValueError(
                    "ActiveBlob.predictions must contain either 'p_success' (v6.1) "
                    "or 'success_v1.p' (v6.2) for Brier score calculation."
                )

        if self.targets is not None and not isinstance(self.targets, dict):
            raise ValueError(f"ActiveBlob.targets must be a dict when provided, got {type(self.targets).__name__!r}")


class BlobStateManager:
    """
    Manages local file persistence for active BLOB1s.

    This provides a safety net for context loss scenarios:
    - When BLOB1 is submitted, it's saved to local state
    - When BLOB2 is submitted, it can look up BLOB1 from local state if DB fails
    - Orphaned BLOBs can be detected and reported

    Thread-safe via atomic file operations.
    """

    def __init__(self, state_dir: Optional[Path] = None):
        """Initialize the state manager.

        Args:
            state_dir: Directory for state files. Defaults to ~/.claude/state/
        """
        self.state_dir = state_dir or DEFAULT_STATE_DIR
        self.state_file = self.state_dir / ACTIVE_BLOBS_FILE
        self._ensure_state_dir()

    def _ensure_state_dir(self) -> None:
        """Create state directory if it doesn't exist."""
        self.state_dir.mkdir(parents=True, exist_ok=True)

    def _load_state(self) -> dict[str, Any]:
        """Load state from file."""
        if not self.state_file.exists():
            return {"blobs": [], "schema_version": "1.0"}

        try:
            with open(self.state_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except (json.JSONDecodeError, OSError) as e:
            logger.warning("blob_state_load_error", error=str(e), file=str(self.state_file))
            return {"blobs": [], "schema_version": "1.0"}

    def _save_state(self, state: dict[str, Any]) -> None:
        """Save state to file atomically."""
        # Write to temp file first, then rename (atomic on most filesystems)
        temp_file = self.state_file.with_suffix(".tmp")
        try:
            with open(temp_file, "w", encoding="utf-8") as f:
                json.dump(state, f, indent=2)
            temp_file.replace(self.state_file)
        except OSError as e:
            logger.warning("blob_state_save_error", error=str(e), file=str(self.state_file))
            # Attempt cleanup
            if temp_file.exists():
                temp_file.unlink(missing_ok=True)

    def save_blob1(self, blob: ActiveBlob) -> None:
        """Save an active BLOB1 to local state.

        Args:
            blob: The BLOB1 to save
        """
        state = self._load_state()
        blobs = state.get("blobs", [])

        # Check for duplicate (idempotency)
        for existing in blobs:
            if existing.get("start_client_request_id") == blob.start_client_request_id:
                # Update existing
                existing.update(asdict(blob))
                self._save_state(state)
                logger.debug(
                    "blob1_updated_in_state",
                    start_client_request_id=blob.start_client_request_id,
                )
                return

        # Add new
        blobs.append(asdict(blob))
        state["blobs"] = blobs
        self._save_state(state)
        logger.info(
            "blob1_saved_to_state",
            start_client_request_id=blob.start_client_request_id,
            agent_code=blob.agent_code,
        )

    def get_blob1(self, start_client_request_id: str) -> Optional[ActiveBlob]:
        """Get a BLOB1 from local state.

        Args:
            start_client_request_id: The client request ID to look up

        Returns:
            The ActiveBlob if found, None otherwise
        """
        state = self._load_state()
        for blob_dict in state.get("blobs", []):
            if blob_dict.get("start_client_request_id") == start_client_request_id:
                return ActiveBlob(**blob_dict)
        return None

    def remove_blob1(self, start_client_request_id: str) -> bool:
        """Remove a BLOB1 from local state (called after successful BLOB2).

        Args:
            start_client_request_id: The client request ID to remove

        Returns:
            True if removed, False if not found
        """
        state = self._load_state()
        blobs = state.get("blobs", [])
        original_count = len(blobs)

        blobs = [b for b in blobs if b.get("start_client_request_id") != start_client_request_id]

        if len(blobs) < original_count:
            state["blobs"] = blobs
            self._save_state(state)
            logger.info(
                "blob1_removed_from_state",
                start_client_request_id=start_client_request_id,
            )
            return True
        return False

    def get_orphaned_blobs(self, max_age_hours: float = 24.0) -> list[ActiveBlob]:
        """Get BLOBs older than max_age_hours (likely orphaned).

        Args:
            max_age_hours: Maximum age in hours before considered orphaned

        Returns:
            List of potentially orphaned ActiveBlobs
        """
        state = self._load_state()
        orphans = []
        cutoff = datetime.now(timezone.utc).timestamp() - (max_age_hours * 3600)

        for blob_dict in state.get("blobs", []):
            started_at_str = blob_dict.get("started_at", "")
            try:
                # Parse ISO format
                started_at = datetime.fromisoformat(started_at_str.replace("Z", "+00:00"))
                if started_at.timestamp() < cutoff:
                    orphans.append(ActiveBlob(**blob_dict))
            except (ValueError, TypeError):
                # Can't parse, consider orphaned
                orphans.append(ActiveBlob(**blob_dict))

        return orphans

    def cleanup_orphans(self, max_age_hours: float = 168.0) -> int:
        """Remove BLOBs older than max_age_hours (default 1 week).

        Args:
            max_age_hours: Maximum age in hours before removal

        Returns:
            Number of BLOBs removed
        """
        state = self._load_state()
        blobs = state.get("blobs", [])
        original_count = len(blobs)
        cutoff = datetime.now(timezone.utc).timestamp() - (max_age_hours * 3600)

        new_blobs = []
        for blob_dict in blobs:
            started_at_str = blob_dict.get("started_at", "")
            try:
                started_at = datetime.fromisoformat(started_at_str.replace("Z", "+00:00"))
                if started_at.timestamp() >= cutoff:
                    new_blobs.append(blob_dict)
            except (ValueError, TypeError):
                # Can't parse, keep it (let manual cleanup handle)
                pass

        removed_count = original_count - len(new_blobs)
        if removed_count > 0:
            state["blobs"] = new_blobs
            self._save_state(state)
            logger.info("blob_orphans_cleaned_up", count=removed_count)

        return removed_count


def async_retry_with_backoff(
    max_retries: int = MAX_RETRIES,
    initial_backoff_ms: int = INITIAL_BACKOFF_MS,
    max_backoff_ms: int = MAX_BACKOFF_MS,
    retryable_exceptions: tuple = (Exception,),
) -> Callable[[Callable[..., Awaitable[T]]], Callable[..., Awaitable[T]]]:
    """Decorator for async retry with exponential backoff.

    STORY-024-002: Async version using asyncio.sleep() instead of time.sleep().
    This is CRITICAL for 1000-agent swarms - time.sleep() blocks the event loop!

    Args:
        max_retries: Maximum number of retry attempts
        initial_backoff_ms: Initial backoff in milliseconds
        max_backoff_ms: Maximum backoff in milliseconds
        retryable_exceptions: Tuple of exceptions that should trigger retry

    Returns:
        Decorated async function with retry logic

    Example:
        @async_retry_with_backoff(max_retries=3, retryable_exceptions=(asyncpg.TooManyConnectionsError,))
        async def fetch_data():
            return await conn.fetch("SELECT ...")
    """

    def decorator(func: Callable[..., Awaitable[T]]) -> Callable[..., Awaitable[T]]:
        @wraps(func)
        async def wrapper(*args: Any, **kwargs: Any) -> T:
            last_exception = None
            backoff_ms = initial_backoff_ms

            for attempt in range(max_retries + 1):
                try:
                    return await func(*args, **kwargs)
                except retryable_exceptions as e:
                    last_exception = e
                    if attempt < max_retries:
                        logger.warning(
                            "async_retry_attempt",
                            function=func.__name__,
                            attempt=attempt + 1,
                            max_retries=max_retries,
                            backoff_ms=backoff_ms,
                            error=str(e),
                        )
                        # CRITICAL: Use asyncio.sleep() NOT time.sleep()
                        await asyncio.sleep(backoff_ms / 1000.0)
                        backoff_ms = min(backoff_ms * 2, max_backoff_ms)
                    else:
                        logger.error(
                            "async_retry_exhausted",
                            function=func.__name__,
                            max_retries=max_retries,
                            error=str(e),
                        )

            # Re-raise last exception after all retries exhausted
            assert last_exception is not None
            raise last_exception

        return wrapper

    return decorator


# Global state manager instance
_state_manager: Optional[BlobStateManager] = None


def get_state_manager() -> BlobStateManager:
    """Get the global BlobStateManager instance."""
    global _state_manager
    if _state_manager is None:
        _state_manager = BlobStateManager()
    return _state_manager


def record_blob1_locally(
    start_client_request_id: str,
    sprint_id: int,
    agent_code: str,
    task_code: str,
    evaluation_id: Optional[str] = None,
    start_hash: Optional[str] = None,
    predictions: Optional[dict[str, Any]] = None,
    targets: Optional[dict[str, Any]] = None,
) -> None:
    """Record a BLOB1 submission to local state file.

    Call this after successful BLOB1 database write to provide
    a backup for context loss scenarios.

    STORY-034-003: Now stores predictions and targets to prevent
    degraded mode from defaulting to p_success=0.5.

    Args:
        start_client_request_id: Unique client request ID
        sprint_id: Sprint number
        agent_code: Agent code (e.g., "blackrod")
        task_code: Task identifier
        evaluation_id: Optional database evaluation ID
        start_hash: Optional tamper-evident hash
        predictions: Full BLOB1 predictions (for degraded-mode Brier scores)
        targets: Full BLOB1 targets (for degraded-mode Brier scores)
    """
    blob = ActiveBlob(
        start_client_request_id=start_client_request_id,
        sprint_id=sprint_id,
        agent_code=agent_code,
        task_code=task_code,
        started_at=datetime.now(timezone.utc).isoformat(),
        evaluation_id=evaluation_id,
        start_hash=start_hash,
        predictions=predictions,
        targets=targets,
    )
    get_state_manager().save_blob1(blob)


def get_blob1_from_local(start_client_request_id: str) -> Optional[ActiveBlob]:
    """Try to retrieve BLOB1 info from local state.

    Use this as fallback when DB lookup fails.

    Args:
        start_client_request_id: The client request ID

    Returns:
        ActiveBlob if found locally, None otherwise
    """
    return get_state_manager().get_blob1(start_client_request_id)


def clear_blob1_locally(start_client_request_id: str) -> bool:
    """Remove BLOB1 from local state after successful BLOB2.

    Args:
        start_client_request_id: The client request ID to clear

    Returns:
        True if removed, False if not found
    """
    return get_state_manager().remove_blob1(start_client_request_id)


def has_active_blobs(state_dir: Path | None = None) -> bool:
    """Check whether at least one active BLOB commitment exists.

    Module-level function safe for use from scripts (no structlog dependency).
    Uses the same file format as BlobStateManager._load_state().

    STORY-121-0-001: BLOB Commitment Enforcement Gate.

    Args:
        state_dir: Directory containing active_blobs.json.
                   Defaults to DEFAULT_STATE_DIR (~/.claude/state/).

    Returns:
        True if at least one active blob exists, False otherwise.
        Returns False on missing file, malformed JSON, or empty blobs list.
    """
    resolved_dir = state_dir or DEFAULT_STATE_DIR
    state_file = resolved_dir / ACTIVE_BLOBS_FILE

    if not state_file.exists():
        return False

    try:
        with open(state_file, "r", encoding="utf-8") as f:
            state = json.load(f)
    except (json.JSONDecodeError, OSError):
        return False

    if not isinstance(state, dict):
        return False

    blobs = state.get("blobs", [])
    if not isinstance(blobs, list):
        return False

    return len(blobs) > 0
