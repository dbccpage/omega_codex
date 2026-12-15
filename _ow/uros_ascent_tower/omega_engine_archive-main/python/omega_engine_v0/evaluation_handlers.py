"""
--- yaml
title: evaluation_handlers
file_name: evaluation_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Evaluation-related tool handlers (v6.2).

Handles: submit_evaluation_start, submit_evaluation_end

Sprint 021: STORY-021-001 v6.2 BLOB Schema Implementation
- Explicit targets with settlement rules (BLOB1)
- Outcomes mapped to targets (BLOB2)
- Per-target Brier scores with aggregate
- Structured duration estimates {p50, p90}

Sprint 021: STORY-021-005 Security Audit Logging
- All evaluation submissions logged with security event type
- Agent code, task code, success/failure tracked

Sprint 016D - Added BLOB resilience:
- Local state file for active BLOB tracking
- Retry logic for transient DB failures
- Graceful degradation when BLOB1 not found

Sprint 041: STORY-041-002 Graphiti Episode Sync
- Fire-and-forget sync of BLOB1/BLOB2 to Graphiti knowledge graph
- Enabled via GRAPHITI_ENABLED=true feature flag
- Does not block primary PostgreSQL write path
"""

import asyncio
import json
import logging
import socket
import sys
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, cast

import structlog
from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result
from anomalon_kernel.domain.events import SprintEvaluationCompleted, SprintEvaluationStarted

from ..database import get_db_connection, is_database_available
from ..integrations import is_graphiti_enabled
from ..security import audit_evaluation_end, audit_evaluation_start
from .blob_converter import extract_legacy_outcomes, extract_legacy_predictions
from .blob_resilience import (
    clear_blob1_locally,
    get_blob1_from_local,
    record_blob1_locally,
)
from .brier_calculator import compute_brier_scores_v62

# Logger for resilience warnings
logger = logging.getLogger(__name__)
# Structured logger for Event Spine
struct_logger = structlog.get_logger()

# Task tracking for fire-and-forget operations (prevents GC and captures exceptions)
_background_tasks: set[asyncio.Task[None]] = set()


def _task_done_callback(task: asyncio.Task[None]) -> None:
    """Remove completed task from tracking set and log any exceptions."""
    _background_tasks.discard(task)
    if task.cancelled():
        return
    exc = task.exception()
    if exc:
        logger.warning("Background task failed: %s", exc, exc_info=exc)

# Add project root to path for imports
project_root = Path(__file__).parent.parent.parent.parent
sys.path.insert(0, str(project_root))

# Import the standalone sprints_eval_v5 module
spec_path = (
    project_root / "sdlc" / "sprints" / "000_sprint_archive" / "011-A-2" / "implementation" / "sprints_eval_v5.py"
)

try:
    # Try to import from proper location
    if spec_path.exists():
        import importlib.util

        spec = importlib.util.spec_from_file_location("sprints_eval_v5", spec_path)
        if spec and spec.loader:
            sprints_eval = importlib.util.module_from_spec(spec)
            # Register module in sys.modules before exec_module for frozen dataclasses
            sys.modules["sprints_eval_v5"] = sprints_eval
            spec.loader.exec_module(sprints_eval)
            ValidationError = sprints_eval.ValidationError
            validate_start_payload = sprints_eval.validate_start_payload
            validate_end_payload = sprints_eval.validate_end_payload
            compute_start_hash = sprints_eval.compute_start_hash
            brier_binary = sprints_eval.brier_binary
        else:
            raise ImportError("Failed to load spec")
    else:
        raise ImportError("Module not found")
except ImportError:
    # Fallback for testing environments
    ValidationError = ValueError

    class DictAsAttrs:
        """Wrapper to access dict keys as attributes for fallback validators."""

        def __init__(self, data: dict):
            self._data = data

        def __getattr__(self, name: str) -> Any:
            if name.startswith("_"):
                raise AttributeError(name)
            return self._data.get(name)

    def validate_start_payload(payload: dict) -> Any:
        """Fallback validator that allows attribute access."""
        return DictAsAttrs(payload)

    def validate_end_payload(payload: dict) -> Any:
        """Fallback validator that allows attribute access."""
        return DictAsAttrs(payload)

    def compute_start_hash(**kwargs: Any) -> str:
        """Fallback hash."""
        return "FALLBACK_HASH"

    def brier_binary(p: float, a: int) -> float:
        """Fallback Brier."""
        return (p - a) ** 2


# STORY-032-008: Brier score computation delegated to brier_calculator.py
def _compute_brier_scores_v62(targets: dict, predictions: dict, outcomes: dict) -> tuple[dict[str, float], float]:
    """Compute per-target Brier scores for v6.2 schema. Delegates to brier_calculator module."""
    return compute_brier_scores_v62(targets, predictions, outcomes)


# STORY-032-008: Legacy conversion delegated to blob_converter.py
def _extract_legacy_predictions(payload: dict) -> tuple[dict, dict]:
    """Convert v6.1 predictions to v6.2 format. Delegates to blob_converter module."""
    return extract_legacy_predictions(payload)


def _extract_legacy_outcomes(payload: dict, targets: dict) -> dict:
    """Convert v6.1 actuals to v6.2 outcomes format. Delegates to blob_converter module."""
    # NOTE: targets param kept for backward API compatibility but unused in delegated function
    return extract_legacy_outcomes(payload, targets)


def _submit_evaluation_start_logic(payload: dict) -> Result[dict, str]:
    """Core logic for START evaluation submission, returning a Result.

    Two-Row Invariant: Writes row 1 to agents.evaluations_sprints with phase='start'.
    Idempotent: if start_client_request_id already exists, returns existing row.

    MANDATORY: predictions MUST include estimated_duration_minutes or the call will FAIL.

    Contains BLOB protocol and Two-Row Invariant logic.  Graphiti sync is
    deliberately kept out of this function (fire-and-forget in the public handler).

    Args:
        payload: START payload with required fields

    Returns:
        Ok with success dict on success, Err with error string on failure.
    """
    if not is_database_available():
        return Ok(
            {
                "success": False,
                "error": "Database unavailable",
                "message": "Cannot submit evaluation without database connection",
            }
        )

    conn = None
    try:
        # Validate payload
        try:
            start = validate_start_payload(payload)
        except ValidationError as e:
            return Ok(
                {
                    "success": False,
                    "error": f"Validation failed: {e}",
                }
            )

        # v6.2: Extract targets and predictions (handles both v6.1 and v6.2 formats)
        targets, v62_predictions = _extract_legacy_predictions(payload)

        # STORY-022-004: Validate p_success is in valid range [0, 1]
        p_success_value = None
        # Check v6.2 format first
        if "success_v1" in v62_predictions:
            p_val = v62_predictions.get("success_v1", {}).get("p")
            if p_val is not None:
                p_success_value = float(p_val)
        # Fall back to v6.1 format
        if p_success_value is None and hasattr(start, "predictions"):
            p_raw = start.predictions.get("p_success") if isinstance(start.predictions, dict) else None
            if p_raw is not None:
                p_success_value = float(p_raw)

        if p_success_value is not None:
            if p_success_value < 0.0 or p_success_value > 1.0:
                return Ok(
                    {
                        "success": False,
                        "error": f"p_success must be in range [0, 1], got {p_success_value}",
                        "message": (
                            f"Probability values must be between 0.0 and 1.0 inclusive. Received: {p_success_value}"
                        ),
                    }
                )

        # STORY-022-007: Validate duration bounds
        # Max duration: 525600 minutes (1 year)
        MAX_DURATION_MINUTES = 525600
        duration_value = None

        # Check v6.2 format
        if "duration_minutes" in v62_predictions:
            dur = v62_predictions["duration_minutes"]
            if isinstance(dur, dict):
                duration_value = dur.get("p50") or dur.get("p90")
            else:
                duration_value = dur

        # Check v6.1 format
        if duration_value is None and hasattr(start, "predictions"):
            dur_raw = (
                start.predictions.get("estimated_duration_minutes") if isinstance(start.predictions, dict) else None
            )
            if dur_raw is not None:
                duration_value = dur_raw

        if duration_value is not None:
            try:
                duration_int = int(duration_value)
                if duration_int < 0:
                    return Ok(
                        {
                            "success": False,
                            "error": f"Duration must be non-negative, got {duration_int}",
                            "message": "Estimated duration cannot be negative.",
                        }
                    )
                if duration_int > MAX_DURATION_MINUTES:
                    return Ok(
                        {
                            "success": False,
                            "error": f"Duration exceeds maximum ({MAX_DURATION_MINUTES} minutes = 1 year), got {duration_int}",
                            "message": f"Estimated duration cannot exceed {MAX_DURATION_MINUTES} minutes (1 year).",
                        }
                    )
            except (TypeError, ValueError):
                pass  # Non-numeric duration, let it pass (may be dict format)

        # MANDATORY: Enforce estimate requirement (FAIL if missing)
        # Check for v6.2 duration_minutes or v6.1 estimated_duration_minutes
        has_duration = "duration_minutes" in v62_predictions or "estimated_duration_minutes" in start.predictions
        if not has_duration:
            return Ok(
                {
                    "success": False,
                    "error": "MANDATORY: duration estimate is required",
                    "message": (
                        "Two-Row Invariant requires estimate at START. "
                        "Add predictions.duration_minutes: {p50, p90} (v6.2) "
                        "or predictions.estimated_duration_minutes (v6.1)."
                    ),
                }
            )

        # Extract duration estimate for v6.2 column
        duration_estimate = v62_predictions.get("duration_minutes")

        # Compute hash
        started_at_iso = datetime.now(timezone.utc).isoformat()
        start_hash = compute_start_hash(
            agent_code=start.agent_code,
            task_code=start.task_code,
            sprint_id=start.sprint_id,
            predictions=start.predictions,
            schema_version=start.schema_version,
            started_at_iso=started_at_iso,
        )

        conn = get_db_connection()
        with conn.cursor() as cur:
            # Check for existing row with same start_client_request_id (idempotency)
            # Check in agents.evaluations_sprints (immutable table)
            cur.execute(
                """
                SELECT evaluation_id
                FROM agents.evaluations_sprints
                WHERE start_client_request_id = %s::uuid
                  AND phase = 'start'
                """,
                (start.start_client_request_id,),
            )
            existing_immutable = cur.fetchone()

            if existing_immutable:
                # Idempotency: return existing row
                return Ok(
                    {
                        "success": True,
                        "idempotent": True,
                        "evaluation_id": str(existing_immutable[0]),
                        "epistemic_state_id": str(existing_immutable[0]),  # Backwards compat
                        "start_hash": start_hash,
                        "message": "START already exists in agents.evaluations_sprints (idempotent)",
                    }
                )

            # Look up agent_id from agent_code
            from ..database import get_agent_id

            agent_id = get_agent_id(conn, start.agent_code)

            if not agent_id:
                return Ok(
                    {
                        "success": False,
                        "error": f"Agent not found: {start.agent_code}",
                        "message": "Agent must exist in agents.agents table",
                    }
                )

            # Build START evaluation JSON for immutable table (v6.2 format)
            start_evaluation_json = {
                "phase": "start",
                "schema_version": "6.2",
                "agent_code": start.agent_code,
                "task_code": start.task_code,
                "sprint_id": start.sprint_id,
                "targets": targets,  # v6.2: Explicit targets with settlement rules
                "predictions": v62_predictions,  # v6.2: Predictions keyed by target
                "start_client_request_id": start.start_client_request_id,
                "start_hash": start_hash,
                "started_at": started_at_iso,
                "hfd_state": getattr(start, "hfd_state", None) or payload.get("hfd_state"),
                "context": getattr(start, "context", None) or payload.get("context"),
            }

            # ROW 1: Insert into agents.evaluations_sprints (immutable) with v6.2 columns
            cur.execute(
                """
                INSERT INTO agents.evaluations_sprints (
                    agent_id,
                    evaluation_json,
                    created_by,
                    phase,
                    agent_code,
                    task_code,
                    sprint_id_int,
                    start_client_request_id,
                    start_hash,
                    schema_version,
                    targets_json,
                    duration_estimate_json
                ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                RETURNING evaluation_id
                """,
                (
                    agent_id,
                    json.dumps(start_evaluation_json),
                    start.agent_code,
                    "start",  # phase
                    start.agent_code,
                    start.task_code,
                    start.sprint_id,  # sprint_id_int
                    start.start_client_request_id,
                    start_hash,
                    "6.2",  # schema_version
                    json.dumps(targets),  # v6.2: targets_json
                    json.dumps(duration_estimate) if duration_estimate else None,  # v6.2: duration_estimate_json
                ),
            )
            immutable_eval_id = cur.fetchone()[0]
            conn.commit()

            # Sprint 016D: Record BLOB1 to local state for resilience
            # STORY-034-003: Now stores predictions and targets for accurate degraded-mode Brier scores
            try:
                record_blob1_locally(
                    start_client_request_id=start.start_client_request_id,
                    sprint_id=start.sprint_id,
                    agent_code=start.agent_code,
                    task_code=start.task_code,
                    evaluation_id=str(immutable_eval_id),
                    start_hash=start_hash,
                    predictions=v62_predictions,
                    targets=targets,
                )
            except Exception as e:
                # Non-fatal: log warning but don't fail the main operation
                logger.warning(
                    "Failed to record BLOB1 to local state: %s",
                    str(e),
                )

            # STORY-021-005: Security audit logging for successful START
            audit_evaluation_start(
                agent_code=start.agent_code,
                task_code=start.task_code,
                sprint_id=start.sprint_id,
                start_client_request_id=start.start_client_request_id,
                success=True,
                evaluation_id=str(immutable_eval_id),
            )

            # S=142: Event Spine Enforcement
            event = SprintEvaluationStarted(
                evaluation_id=str(immutable_eval_id),
                agent_code=start.agent_code,
                task_code=start.task_code,
                sprint_id=start.sprint_id,
                schema_version="6.2",
                start_hash=start_hash,
                metadata={"client_request_id": start.start_client_request_id},
            )
            struct_logger.info("domain_event", event_type="SprintEvaluationStarted", payload=asdict(event))

            return Ok(
                {
                    "success": True,
                    "idempotent": False,
                    "evaluation_id": str(immutable_eval_id),
                    "epistemic_state_id": str(immutable_eval_id),  # Backwards compat
                    "start_hash": start_hash,
                    "agent_code": start.agent_code,
                    "task_code": start.task_code,
                    "sprint_id": start.sprint_id,
                    "schema_version": "6.2",
                    "targets": targets,  # v6.2: Return targets for reference
                    "message": "START row written to agents.evaluations_sprints (phase='start', schema=v6.2)",
                }
            )

    except Exception as e:
        if conn:
            conn.rollback()
        # STORY-021-005: Security audit logging for failed START
        audit_evaluation_start(
            agent_code=payload.get("agent_code", "unknown"),
            task_code=payload.get("task_code", "unknown"),
            sprint_id=payload.get("sprint_id", 0),
            start_client_request_id=payload.get("start_client_request_id", "unknown"),
            success=False,
            error=str(e),
        )
        return Err(f"START evaluation failed: {e}")
    finally:
        if conn:
            conn.close()


def _submit_evaluation_end_logic(payload: dict) -> Result[dict, str]:
    """Core logic for END evaluation submission, returning a Result.

    Two-Row Invariant: Writes row 2 to agents.evaluations_sprints with phase='end'.
    Idempotent: if end_client_request_id already exists, returns existing row.

    Contains BLOB protocol, Two-Row Invariant, and Brier score logic.  Graphiti
    sync is deliberately kept out of this function (fire-and-forget in the
    public handler).

    Args:
        payload: END payload with required fields

    Returns:
        Ok with success dict on success, Err with error string on failure.
    """
    if not is_database_available():
        return Ok(
            {
                "success": False,
                "error": "Database unavailable",
                "message": "Cannot submit evaluation without database connection",
            }
        )

    conn = None
    try:
        # Validate payload
        try:
            end = validate_end_payload(payload)
        except ValidationError as e:
            return Ok(
                {
                    "success": False,
                    "error": f"Validation failed: {e}",
                }
            )

        conn = get_db_connection()
        with conn.cursor() as cur:
            # Check for existing END row in agents.evaluations_sprints (idempotency)
            lookup_request_id = end.start_client_request_id or (
                # If epistemic_state_id provided, we need to look up start_client_request_id
                None
            )

            if lookup_request_id:
                cur.execute(
                    """
                    SELECT evaluation_id, brier_score
                    FROM agents.evaluations_sprints
                    WHERE start_client_request_id = %s::uuid
                      AND phase = 'end'
                    """,
                    (lookup_request_id,),
                )
                existing_end = cur.fetchone()
                if existing_end:
                    return Ok(
                        {
                            "success": True,
                            "idempotent": True,
                            "evaluation_id": str(existing_end[0]),
                            "epistemic_state_id": str(existing_end[0]),  # Backwards compat
                            "brier_score": float(existing_end[1]) if existing_end[1] else None,
                            "message": "END already exists in agents.evaluations_sprints (idempotent)",
                        }
                    )

            # Find START row to get predictions for Brier calculation
            if end.start_client_request_id:
                cur.execute(
                    """
                    SELECT evaluation_id, evaluation_json
                    FROM agents.evaluations_sprints
                    WHERE start_client_request_id = %s::uuid
                      AND phase = 'start'
                    """,
                    (end.start_client_request_id,),
                )
            elif end.epistemic_state_id:
                # If only epistemic_state_id provided, look it up directly
                # Handle both UUID string and integer formats
                eval_id = end.epistemic_state_id
                if isinstance(eval_id, str):
                    # UUID string format - cast in query
                    cur.execute(
                        """
                        SELECT evaluation_id, evaluation_json
                        FROM agents.evaluations_sprints
                        WHERE evaluation_id = %s::uuid
                          AND phase = 'start'
                        """,
                        (eval_id,),
                    )
                else:
                    # Integer format (legacy)
                    cur.execute(
                        """
                        SELECT evaluation_id, evaluation_json
                        FROM agents.evaluations_sprints
                        WHERE evaluation_id = %s
                          AND phase = 'start'
                        """,
                        (eval_id,),
                    )
            else:
                return Ok(
                    {
                        "success": False,
                        "error": "Must provide evaluation_id (epistemic_state_id) or start_client_request_id",
                    }
                )

            start_row = cur.fetchone()
            if not start_row:
                # Sprint 016D: Graceful degradation - try local state fallback
                lookup_id = end.start_client_request_id or str(end.epistemic_state_id)
                local_blob = get_blob1_from_local(lookup_id) if lookup_id else None

                if local_blob:
                    # Found in local state - create synthetic start_row data
                    logger.warning(
                        "BLOB1 not found in DB but found in local state. "
                        "Proceeding with graceful degradation. "
                        "start_client_request_id=%s",
                        lookup_id,
                    )
                    # STORY-034-003: Use stored predictions/targets from local state
                    # Fall back to p=0.5 only if predictions weren't stored (old data)
                    stored_predictions = (
                        {"p_success": 0.5} if local_blob.predictions is None else local_blob.predictions
                    )
                    stored_targets = {} if local_blob.targets is None else local_blob.targets

                    # Use local data to populate what we need
                    start_eval_json = {
                        "agent_code": local_blob.agent_code,
                        "task_code": local_blob.task_code,
                        "sprint_id": local_blob.sprint_id,
                        "predictions": stored_predictions,
                        "targets": stored_targets,
                        "start_client_request_id": local_blob.start_client_request_id,
                    }
                    start_eval_id = local_blob.evaluation_id
                    # Flag this as degraded mode
                    degraded_mode = True
                else:
                    # Sprint 016D: Log warning instead of hard failure
                    logger.warning(
                        "BLOB1 not found in DB or local state. Two-Row Invariant softly violated. lookup_id=%s",
                        lookup_id,
                    )
                    return Ok(
                        {
                            "success": False,
                            "error": "START evaluation not found in agents.evaluations_sprints or local state",
                            "message": (
                                "Two-Row Invariant requires START row before END row. "
                                "Consider re-submitting BLOB1 if context was lost."
                            ),
                            "degraded": True,
                        }
                    )
            else:
                degraded_mode = False
                start_eval_id, start_eval_json = start_row
                if isinstance(start_eval_json, str):
                    start_eval_json = json.loads(start_eval_json)

            agent_code: str = str(start_eval_json.get("agent_code", ""))
            task_code: str = str(start_eval_json.get("task_code", ""))
            sprint_id = start_eval_json.get("sprint_id")  # Extract sprint_id from START row
            predictions_raw = start_eval_json.get("predictions", {})
            predictions: dict = predictions_raw if isinstance(predictions_raw, dict) else {}
            start_client_request_id_raw = start_eval_json.get("start_client_request_id")
            start_client_request_id: str | None = (
                str(start_client_request_id_raw) if start_client_request_id_raw else None
            )

            # v6.2: Extract targets from START row (may be empty for v6.1 data)
            targets: dict[str, Any] = cast(dict[str, Any], start_eval_json.get("targets", {})) or {}
            if not targets:
                # Create default target for backwards compatibility
                targets = {
                    "success_v1": {
                        "type": "boolean",
                        "statement": "Task completes successfully",
                        "settlement_rule": "Manual assessment",
                    }
                }

            # v6.2: Extract outcomes (handles both v6.2 outcomes and v6.1 actuals)
            outcomes = _extract_legacy_outcomes(payload, targets)

            # v6.2: Compute per-target Brier scores
            brier_scores, brier_score = _compute_brier_scores_v62(targets, predictions, outcomes)

            # Fallback: If no per-target Brier computed, use legacy calculation
            if not brier_scores and "actuals" in payload:
                p_success = float(predictions.get("success_v1", {}).get("p", predictions.get("p_success", 0.5)))
                actual = int(float(payload["actuals"].get("actual", 0)))
                brier_score = brier_binary(p_success, actual)
                brier_scores = {"success_v1": brier_score}

            # Extract actual duration if provided
            actual_duration = payload.get("actuals", {}).get("actual_duration_minutes")
            if not actual_duration and "duration_minutes" in outcomes:
                actual_duration = outcomes["duration_minutes"].get("value")

            # Look up agent_id from agent_code
            from ..database import get_agent_id

            agent_id = get_agent_id(conn, agent_code)

            if not agent_id:
                return Ok(
                    {
                        "success": False,
                        "error": f"Agent not found: {agent_code}",
                    }
                )

            # Build END evaluation JSON for immutable table (v6.2 format)
            completed_at = datetime.now(timezone.utc).isoformat()
            end_evaluation_json = {
                "phase": "end",
                "schema_version": "6.2",
                "agent_code": agent_code,
                "task_code": task_code,
                "sprint_id": sprint_id,  # Include sprint_id in END JSON
                "targets": targets,  # v6.2: Copy targets from START
                "predictions": predictions,  # Copy from START for reference
                "outcomes": outcomes,  # v6.2: Actual outcomes keyed by target
                "actuals": payload.get("actuals", {}),  # Backwards compat
                "outcome": end.outcome if hasattr(end, "outcome") else payload.get("outcome", {}),
                "brier_scores": brier_scores,  # v6.2: Per-target Brier scores
                "brier_score": brier_score,  # Aggregate Brier score
                "frankfurt_self_check": end.frankfurt_self_check,
                "start_client_request_id": start_client_request_id,
                "end_client_request_id": end.end_client_request_id,
                "completed_at": completed_at,
            }

            # ROW 2: Insert into agents.evaluations_sprints (immutable) with v6.2 columns
            cur.execute(
                """
                INSERT INTO agents.evaluations_sprints (
                    agent_id,
                    evaluation_json,
                    created_by,
                    phase,
                    agent_code,
                    task_code,
                    sprint_id_int,
                    start_client_request_id,
                    end_client_request_id,
                    start_evaluation_id,
                    brier_score,
                    schema_version,
                    outcomes_json,
                    brier_scores_json,
                    actual_duration_minutes
                ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                RETURNING evaluation_id
                """,
                (
                    agent_id,
                    json.dumps(end_evaluation_json),
                    agent_code,
                    "end",  # phase
                    agent_code,
                    task_code,
                    sprint_id,  # sprint_id_int
                    start_client_request_id,
                    end.end_client_request_id,
                    start_eval_id,  # FK to START row
                    brier_score,
                    "6.2",  # schema_version
                    json.dumps(outcomes),  # v6.2: outcomes_json
                    json.dumps(brier_scores),  # v6.2: brier_scores_json
                    actual_duration,  # v6.2: actual_duration_minutes
                ),
            )
            immutable_eval_id = cur.fetchone()[0]

            conn.commit()

            # Sprint 016D: Clear BLOB1 from local state after successful BLOB2
            try:
                if start_client_request_id:
                    clear_blob1_locally(start_client_request_id)
            except Exception as e:
                # Non-fatal: log warning but don't fail the main operation
                logger.warning(
                    "Failed to clear BLOB1 from local state: %s",
                    str(e),
                )

            # STORY-021-005: Security audit logging for successful END
            audit_evaluation_end(
                agent_code=agent_code,
                start_client_request_id=start_client_request_id,
                end_client_request_id=end.end_client_request_id,
                success=True,
                brier_score=brier_score,
                evaluation_id=str(immutable_eval_id),
            )

            # S=142: Event Spine Enforcement
            event_completed = SprintEvaluationCompleted(
                evaluation_id=str(immutable_eval_id),
                start_evaluation_id=str(start_eval_id) if start_eval_id else "",
                agent_code=agent_code,
                task_code=task_code,
                sprint_id=sprint_id,
                brier_score=brier_score,
                success=True,
                schema_version="6.2",
            )
            struct_logger.info("domain_event", event_type="SprintEvaluationCompleted", payload=asdict(event_completed))

            result = {
                "success": True,
                "idempotent": False,
                "evaluation_id": str(immutable_eval_id),
                "epistemic_state_id": str(immutable_eval_id),  # Backwards compat
                "start_evaluation_id": str(start_eval_id) if start_eval_id else None,
                "brier_score": brier_score,
                "brier_scores": brier_scores,  # v6.2: Per-target Brier scores
                "outcomes": outcomes,  # v6.2: Outcomes keyed by target
                "agent_code": agent_code,
                "task_code": task_code,  # Sprint 041: For Graphiti sync
                "sprint_id": sprint_id,  # Sprint 041: For Graphiti sync
                "predictions": predictions,  # Sprint 041: For Graphiti sync
                "schema_version": "6.2",
                "message": "END row written to agents.evaluations_sprints (phase='end', schema=v6.2). Two-Row Invariant satisfied.",
            }

            # Sprint 016D: Flag if we used graceful degradation
            if degraded_mode:
                result["degraded"] = True
                result["message"] = (
                    "END row written (DEGRADED MODE - BLOB1 was from local state, schema=v6.2). Brier score may be approximate."
                )

            return Ok(result)

    except Exception as e:
        if conn:
            conn.rollback()
        # STORY-021-005: Security audit logging for failed END
        audit_evaluation_end(
            agent_code=payload.get("agent_code", "unknown"),
            start_client_request_id=payload.get("start_client_request_id"),
            end_client_request_id=payload.get("end_client_request_id", "unknown"),
            success=False,
            error=str(e),
        )
        return Err(f"END evaluation failed: {e}")
    finally:
        if conn:
            conn.close()


async def _sync_blob_to_graphiti(
    episode_type: str,
    agent_code: str,
    task_code: str,
    sprint_id: int,
    predictions: dict,
    actuals: dict | None = None,
    outcome: dict | None = None,
    brier_score: float | None = None,
    hfd_state: dict | None = None,
) -> None:
    """Fire-and-forget sync of BLOB evaluation to Graphiti knowledge graph.

    Sprint 041: STORY-041-002
    - Does not block primary PostgreSQL write
    - Failures are logged but do not propagate
    - Only called when GRAPHITI_ENABLED=true
    """
    if not is_graphiti_enabled():
        return

    try:
        # Lazy import to avoid loading heavy deps when disabled
        from ..integrations.graphiti_client import (
            add_blob_episode,
            format_blob1_episode,
            format_blob2_episode,
        )

        # Format episode content based on type
        if episode_type == "blob1":
            content = format_blob1_episode(
                agent_code=agent_code,
                task_code=task_code,
                sprint_id=sprint_id,
                predictions=predictions,
                hfd_state=hfd_state,
            )
        else:
            content = format_blob2_episode(
                agent_code=agent_code,
                task_code=task_code,
                sprint_id=sprint_id,
                predictions=predictions,
                actuals=actuals or {},
                outcome=outcome or {},
                brier_score=brier_score or 0.0,
            )

        # Fire-and-forget episode creation
        result = await add_blob_episode(
            episode_type=episode_type,
            agent_code=agent_code,
            task_code=task_code,
            sprint_id=sprint_id,
            content=content,
        )

        if result.get("status") == "success":
            logger.info(
                "Graphiti %s episode synced: %s for %s/%s",
                episode_type.upper(),
                result.get("episode_uuid"),
                agent_code,
                task_code,
            )
        elif result.get("status") == "skipped":
            logger.debug("Graphiti sync skipped: %s", result.get("reason"))
        else:
            logger.warning("Graphiti sync failed: %s", result.get("error"))

    except Exception as e:
        # Non-fatal: log error but don't propagate
        logger.warning("Graphiti %s sync error (non-fatal): %s", episode_type.upper(), str(e))


async def handle_submit_evaluation_start(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle submit_evaluation_start tool call."""
    rail_result = _submit_evaluation_start_logic(arguments)

    # Unwrap the Result -- Err means unexpected infrastructure failure
    if isinstance(rail_result, Err):
        return [TextContent(type="text", text=f"Failed to record START evaluation: {rail_result.error}")]

    result = rail_result.value

    if result["success"]:
        # Sprint 041: Fire-and-forget Graphiti sync (only for new, non-idempotent submissions)
        if not result.get("idempotent") and is_graphiti_enabled():
            task = asyncio.create_task(
                _sync_blob_to_graphiti(
                    episode_type="blob1",
                    agent_code=result["agent_code"],
                    task_code=result["task_code"],
                    sprint_id=result["sprint_id"],
                    predictions=arguments.get("predictions", {}),
                    hfd_state=arguments.get("hfd_state"),
                ),
                name="graphiti_sync_blob1",
            )
            _background_tasks.add(task)
            task.add_done_callback(_task_done_callback)

        if result.get("idempotent"):
            return [
                TextContent(
                    type="text",
                    text=(
                        f"START evaluation already exists (idempotent)\n"
                        f"  Evaluation ID: {result['evaluation_id']}\n"
                        f"  Start Hash: {result['start_hash']}\n"
                        f"  Message: {result['message']}"
                    ),
                )
            ]
        else:
            return [
                TextContent(
                    type="text",
                    text=(
                        f"START evaluation recorded! (Row 1 of 2)\n"
                        f"  Evaluation ID: {result['evaluation_id']}\n"
                        f"  Start Hash: {result['start_hash']}\n"
                        f"  Agent: {result['agent_code']}\n"
                        f"  Task: {result['task_code']}\n"
                        f"  Sprint: {result['sprint_id']}\n"
                        f"  Schema: v{result['schema_version']}\n"
                        f"  Table: agents.evaluations_sprints (phase='start')"
                    ),
                )
            ]
    else:
        error_msg = result.get("error", "Unknown error")
        extra_msg = result.get("message", "")
        return [
            TextContent(
                type="text",
                text=f"Failed to record START evaluation: {error_msg}\n{extra_msg}".strip(),
            )
        ]


async def handle_submit_evaluation_end(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle submit_evaluation_end tool call."""
    rail_result = _submit_evaluation_end_logic(arguments)

    # Unwrap the Result -- Err means unexpected infrastructure failure
    if isinstance(rail_result, Err):
        return [TextContent(type="text", text=f"Failed to record END evaluation: {rail_result.error}")]

    result = rail_result.value

    if result["success"]:
        # Sprint 041: Fire-and-forget Graphiti sync (only for new, non-idempotent submissions)
        if not result.get("idempotent") and is_graphiti_enabled():
            task = asyncio.create_task(
                _sync_blob_to_graphiti(
                    episode_type="blob2",
                    agent_code=result["agent_code"],
                    task_code=result.get("task_code", "unknown"),
                    sprint_id=result.get("sprint_id", 0),
                    predictions=result.get("predictions", {}),
                    actuals=arguments.get("actuals", {}),
                    outcome=arguments.get("outcome", {}),
                    brier_score=result.get("brier_score"),
                ),
                name="graphiti_sync_blob2",
            )
            _background_tasks.add(task)
            task.add_done_callback(_task_done_callback)

        if result.get("idempotent"):
            return [
                TextContent(
                    type="text",
                    text=(
                        f"END evaluation already exists (idempotent)\n"
                        f"  Evaluation ID: {result['evaluation_id']}\n"
                        f"  Brier Score: {result.get('brier_score', 'N/A')}\n"
                        f"  Message: {result['message']}"
                    ),
                )
            ]
        else:
            return [
                TextContent(
                    type="text",
                    text=(
                        f"END evaluation recorded! (Row 2 of 2)\n"
                        f"  Evaluation ID: {result['evaluation_id']}\n"
                        f"  Start Evaluation ID: {result.get('start_evaluation_id', 'N/A')}\n"
                        f"  Brier Score: {result['brier_score']:.4f}\n"
                        f"  Agent: {result['agent_code']}\n"
                        f"  Schema: v{result['schema_version']}\n"
                        f"  Table: agents.evaluations_sprints (phase='end')\n"
                        f"  Two-Row Invariant: SATISFIED"
                    ),
                )
            ]
    else:
        error_msg = result.get("error", "Unknown error")
        extra_msg = result.get("message", "")
        return [
            TextContent(
                type="text",
                text=f"Failed to record END evaluation: {error_msg}\n{extra_msg}".strip(),
            )
        ]


# =========================================================================
# Sprint 048 - Autoskill Integration Handlers
# =========================================================================


async def _query_sprint_lessons_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for querying sprint lessons, returning a Result.

    Sprint 048 - STORY-048-004: Aggregate lessons_learned from BLOB2 submissions.

    Args:
        arguments: Tool arguments containing sprint_id.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from ..database import get_db_pool, is_database_available
    from ..errors import database_unavailable_error, error_response

    try:
        if not is_database_available():
            return Ok(error_response(database_unavailable_error()))

        sprint_id = arguments.get("sprint_id")
        if not sprint_id:
            return Ok([TextContent(type="text", text="Error: sprint_id is required")])

        pool = await get_db_pool()

        async with pool.acquire() as conn:
            # Query all BLOB2 submissions with lessons_learned for this sprint
            query = """
                SELECT
                    evaluation_id,
                    agent_code,
                    task_code,
                    evaluation_json->'lessons_learned' as lessons
                FROM agents.evaluations_sprints
                WHERE sprint_id_int = $1
                  AND phase = 'end'
                  AND evaluation_json->'lessons_learned' IS NOT NULL
                ORDER BY created_at DESC
            """
            rows = await conn.fetch(query, sprint_id)

            if not rows:
                return Ok(
                    [
                        TextContent(
                            type="text",
                            text=f"No lessons_learned found for Sprint {sprint_id}",
                        )
                    ]
                )

            # Aggregate lessons by skill
            skill_candidates: dict[str, list[dict]] = {}
            total_corrections = 0

            for row in rows:
                lessons = row["lessons"]
                if isinstance(lessons, str):
                    lessons = json.loads(lessons)

                if lessons:
                    total_corrections += lessons.get("corrections_detected", 0)

                    for candidate in lessons.get("skill_candidates", []):
                        skill = candidate.get("skill", "unknown")
                        if skill not in skill_candidates:
                            skill_candidates[skill] = []
                        skill_candidates[skill].append(
                            {
                                "agent": row["agent_code"],
                                "task": row["task_code"],
                                "signal": candidate.get("signal"),
                                "confidence": candidate.get("confidence"),
                            }
                        )

            # Format output
            lines = [
                f"# Sprint {sprint_id} Lessons Summary",
                "",
                f"**Total Evaluations with Lessons:** {len(rows)}",
                f"**Total Corrections Detected:** {total_corrections}",
                "",
            ]

            if skill_candidates:
                lines.append("## Skill Candidates by Frequency")
                lines.append("")

                # Sort by frequency
                sorted_skills = sorted(
                    skill_candidates.items(),
                    key=lambda x: len(x[1]),
                    reverse=True,
                )

                for skill, occurrences in sorted_skills:
                    high_conf = sum(1 for o in occurrences if o.get("confidence") == "HIGH")
                    med_conf = sum(1 for o in occurrences if o.get("confidence") == "MEDIUM")
                    lines.append(f"### {skill} ({len(occurrences)} occurrences)")
                    lines.append(f"- HIGH confidence: {high_conf}")
                    lines.append(f"- MEDIUM confidence: {med_conf}")
                    lines.append("")

            return Ok([TextContent(type="text", text="\n".join(lines))])
    except Exception as e:
        return Err(f"Error querying sprint lessons: {e}")


async def handle_query_sprint_lessons(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle query_sprint_lessons tool call."""
    result = await _query_sprint_lessons_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return [TextContent(type="text", text=f"Error: {result.error}")]


async def _get_sprint_autoskill_summary_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting sprint autoskill summary, returning a Result.

    Sprint 048 - STORY-048-004: Get autoskill recommendations for retrospective.

    Args:
        arguments: Tool arguments containing sprint_id.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from ..database import get_db_pool, is_database_available
    from ..errors import database_unavailable_error, error_response

    try:
        if not is_database_available():
            return Ok(error_response(database_unavailable_error()))

        sprint_id = arguments.get("sprint_id")
        if not sprint_id:
            return Ok([TextContent(type="text", text="Error: sprint_id is required")])

        pool = await get_db_pool()

        async with pool.acquire() as conn:
            # Get all lessons_learned from this sprint
            query = """
                SELECT
                    evaluation_json->'lessons_learned' as lessons
                FROM agents.evaluations_sprints
                WHERE sprint_id_int = $1
                  AND phase = 'end'
                  AND evaluation_json->'lessons_learned' IS NOT NULL
            """
            rows = await conn.fetch(query, sprint_id)

            # Aggregate skill candidates
            skill_votes: dict[str, dict] = {}

            for row in rows:
                lessons = row["lessons"]
                if isinstance(lessons, str):
                    lessons = json.loads(lessons)

                for candidate in lessons.get("skill_candidates", []):
                    skill = candidate.get("skill", "unknown")
                    confidence = candidate.get("confidence", "MEDIUM")

                    if skill not in skill_votes:
                        skill_votes[skill] = {
                            "high_votes": 0,
                            "medium_votes": 0,
                            "signals": [],
                        }

                    if confidence == "HIGH":
                        skill_votes[skill]["high_votes"] += 1
                    else:
                        skill_votes[skill]["medium_votes"] += 1

                    signal = candidate.get("signal")
                    if signal and signal not in skill_votes[skill]["signals"]:
                        skill_votes[skill]["signals"].append(signal)

            if not skill_votes:
                return Ok(
                    [
                        TextContent(
                            type="text",
                            text=f"No autoskill recommendations found for Sprint {sprint_id}",
                        )
                    ]
                )

            # Build recommendation summary
            lines = [
                f"# Autoskill Summary - Sprint {sprint_id}",
                "",
                "## Recommended Skill Updates",
                "",
            ]

            # Sort by total votes (high weighted 2x)
            sorted_skills = sorted(
                skill_votes.items(),
                key=lambda x: x[1]["high_votes"] * 2 + x[1]["medium_votes"],
                reverse=True,
            )

            for skill, votes in sorted_skills[:10]:  # Top 10
                total = votes["high_votes"] * 2 + votes["medium_votes"]
                recommendation = "APPROVE" if votes["high_votes"] >= 2 else "REVIEW"
                lines.append(f"### {skill}")
                lines.append(f"- Recommendation: **{recommendation}**")
                lines.append(f"- HIGH confidence votes: {votes['high_votes']}")
                lines.append(f"- MEDIUM confidence votes: {votes['medium_votes']}")
                lines.append(f"- Weighted score: {total}")
                if votes["signals"]:
                    lines.append(f"- Sample signals: {', '.join(votes['signals'][:3])}")
                lines.append("")

            # Add batch approval section
            lines.append("## Batch Approval")
            lines.append("")
            auto_approve = [s for s, v in sorted_skills if v["high_votes"] >= 2]
            if auto_approve:
                lines.append(f"**Auto-approve candidates:** {', '.join(auto_approve[:5])}")
            else:
                lines.append("No candidates meet auto-approval threshold (2+ HIGH votes)")

            return Ok([TextContent(type="text", text="\n".join(lines))])
    except Exception as e:
        return Err(f"Error getting autoskill summary: {e}")


async def handle_get_sprint_autoskill_summary(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_sprint_autoskill_summary tool call."""
    result = await _get_sprint_autoskill_summary_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return [TextContent(type="text", text=f"Error: {result.error}")]


# =========================================================================
# Sprint 113-0 - BLOB Health Check
# STORY-113-0-001: Actionable diagnostics for BLOB tracking availability
# =========================================================================


def _blob_health_check_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for BLOB health check, returning a Result.

    Checks:
    1. PostgreSQL reachability (socket test to configured host:port)
    2. sdlc database accessible (can open connection)
    3. agents.evaluations_sprints table exists (can query)

    Sprint 113-0: STORY-113-0-001

    Args:
        arguments: Tool arguments (currently unused).

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        from ..config import DB_HOST, DB_NAME, DB_PORT

        checks: dict[str, dict[str, Any]] = {}
        overall_status = "healthy"

        # ---- Check 1: PostgreSQL socket reachability ----
        try:
            sock = socket.create_connection(
                (DB_HOST, int(DB_PORT)),
                timeout=3,
            )
            sock.close()
            checks["postgresql_reachable"] = {
                "status": "pass",
                "host": DB_HOST,
                "port": int(DB_PORT),
                "message": f"PostgreSQL is reachable at {DB_HOST}:{DB_PORT}",
            }
        except OSError as exc:
            checks["postgresql_reachable"] = {
                "status": "fail",
                "host": DB_HOST,
                "port": int(DB_PORT),
                "message": f"Cannot connect to PostgreSQL at {DB_HOST}:{DB_PORT}: {exc}",
                "troubleshooting": [
                    f"Verify PostgreSQL service is running: pg_isready -h {DB_HOST} -p {DB_PORT}",
                    "GCP Cloud SQL instance: project-6146cfce-248b-4f01-b42:us-central1:anomalon-db-01",
                    "Check PG_HOST and PG_PORT in .env (should be 34.28.15.236:5432)",
                ],
            }
            overall_status = "unhealthy"

        # ---- Check 2: sdlc database accessible ----
        if checks["postgresql_reachable"]["status"] == "pass":
            try:
                conn = get_db_connection()
                with conn.cursor() as cur:
                    cur.execute("SELECT current_database()")
                    db_name = cur.fetchone()[0]
                conn.close()
                checks["sdlc_database_accessible"] = {
                    "status": "pass",
                    "database": db_name,
                    "message": f"Database '{db_name}' is accessible",
                }
            except Exception as exc:
                checks["sdlc_database_accessible"] = {
                    "status": "fail",
                    "database": DB_NAME,
                    "message": f"Cannot access database '{DB_NAME}': {exc}",
                    "troubleshooting": [
                        f"Verify database exists: psql -U postgres -c '\\l' | grep {DB_NAME}",
                        f"Create if missing: createdb -U postgres {DB_NAME}",
                        "Check PG_DB, PG_USER, PG_PASSWORD environment variables",
                    ],
                }
                overall_status = "unhealthy"
        else:
            checks["sdlc_database_accessible"] = {
                "status": "skip",
                "database": DB_NAME,
                "message": "Skipped: PostgreSQL not reachable",
            }
            overall_status = "unhealthy"

        # ---- Check 3: agents.evaluations_sprints table exists ----
        if checks.get("sdlc_database_accessible", {}).get("status") == "pass":
            try:
                conn = get_db_connection()
                with conn.cursor() as cur:
                    cur.execute(
                        """
                        SELECT EXISTS (
                            SELECT FROM information_schema.tables
                            WHERE table_schema = 'agents'
                            AND table_name = 'evaluations_sprints'
                        )
                        """
                    )
                    table_exists = cur.fetchone()[0]
                conn.close()

                if table_exists:
                    checks["evaluations_table_exists"] = {
                        "status": "pass",
                        "table": "agents.evaluations_sprints",
                        "message": "Table agents.evaluations_sprints exists",
                    }
                else:
                    checks["evaluations_table_exists"] = {
                        "status": "fail",
                        "table": "agents.evaluations_sprints",
                        "message": "Table agents.evaluations_sprints does not exist",
                        "troubleshooting": [
                            "Run SDLC migrations: alembic -c alembic_sdlc.ini upgrade head",
                            "Verify agents schema exists: psql -d sdlc -c '\\dn' | grep agents",
                        ],
                    }
                    overall_status = "unhealthy"
            except Exception as exc:
                checks["evaluations_table_exists"] = {
                    "status": "fail",
                    "table": "agents.evaluations_sprints",
                    "message": f"Error checking table: {exc}",
                    "troubleshooting": [
                        "Run SDLC migrations: alembic -c alembic_sdlc.ini upgrade head",
                    ],
                }
                overall_status = "unhealthy"
        else:
            checks["evaluations_table_exists"] = {
                "status": "skip",
                "table": "agents.evaluations_sprints",
                "message": "Skipped: database not accessible",
            }

        # ---- Build result ----
        health_result = {
            "overall_status": overall_status,
            "checks": checks,
            "summary": _build_health_summary(checks, overall_status),
        }

        return Ok([TextContent(type="text", text=json.dumps(health_result, indent=2, default=str))])
    except Exception as e:
        return Err(f"Error performing BLOB health check: {e}")


async def handle_blob_health_check(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle blob_health_check tool call."""
    result = _blob_health_check_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return [TextContent(type="text", text=f"Error: {result.error}")]


def _build_health_summary(checks: dict[str, dict[str, Any]], overall_status: str) -> str:
    """Build a human-readable summary of health check results."""
    if overall_status == "healthy":
        return (
            "BLOB tracking infrastructure is healthy. "
            "All checks passed: PostgreSQL reachable, sdlc database accessible, "
            "evaluations_sprints table exists."
        )

    failed = [name for name, check in checks.items() if check["status"] == "fail"]
    skipped = [name for name, check in checks.items() if check["status"] == "skip"]

    parts = ["BLOB tracking infrastructure is UNHEALTHY."]
    if failed:
        parts.append(f"Failed checks: {', '.join(failed)}.")
    if skipped:
        parts.append(f"Skipped checks: {', '.join(skipped)}.")
    parts.append(
        "Tools ARE registered in server.py -- this is a DB connectivity issue, not a config issue. "
        "Fix the first failing check and re-run."
    )
    return " ".join(parts)
