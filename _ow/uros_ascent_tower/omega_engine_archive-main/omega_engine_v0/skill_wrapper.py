"""
--- yaml
title: skill_wrapper
file_name: skill_wrapper.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
BLOB Wrapper for Skill Invocations (v5.4).

Automatically injects BLOB1 (START) and BLOB2 (END) evaluations around skill executions.
Ensures Two-Row Invariant is satisfied for every skill invocation.

Usage:
    from .skill_wrapper import wrap_skill_invocation

    # In skill handler:
    result = await wrap_skill_invocation(
        slug="fastapi-endpoint",
        agent_name="developers",
        task_code="TASK-001",
        sprint_id=14,
        execute_skill_fn=lambda: scaffold_skill_files(...),
        predictions={"p_success": 0.85, "estimated_duration_minutes": 5},
    )
"""

import logging
import time
import uuid
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Callable, TypeVar

from anomalon_kernel.domain import Err

from .handlers.evaluation_handlers import _submit_evaluation_end_logic, _submit_evaluation_start_logic

logger = logging.getLogger(__name__)

T = TypeVar("T")


@dataclass(frozen=True)
class BlobContext:
    """Context for BLOB submission containing IDs and timing. slug matches sdlc.agents.skills.slug."""

    start_client_request_id: str
    end_client_request_id: str
    started_at: datetime
    agent_name: str
    task_code: str
    sprint_id: int
    slug: str
    predictions: dict[str, Any]

    @classmethod
    def create(
        cls,
        agent_name: str,
        task_code: str,
        sprint_id: int,
        slug: str,
        predictions: dict[str, Any],
    ) -> "BlobContext":
        """Create a new BlobContext with auto-generated UUIDs."""
        return cls(
            start_client_request_id=str(uuid.uuid4()),
            end_client_request_id=str(uuid.uuid4()),
            started_at=datetime.now(timezone.utc),
            agent_name=agent_name,
            task_code=task_code,
            sprint_id=sprint_id,
            slug=slug,
            predictions=predictions,
        )


@dataclass
class SkillInvocationResult:
    """Result of a wrapped skill invocation."""

    success: bool
    skill_result: Any
    blob1_result: dict[str, Any]
    blob2_result: dict[str, Any]
    duration_seconds: float
    brier_score: float | None
    error: str | None = None

    @property
    def evaluation_id(self) -> str | None:
        """Get the evaluation ID from BLOB1."""
        return self.blob1_result.get("evaluation_id")

    @property
    def start_client_request_id(self) -> str | None:
        """Get the start_client_request_id from BLOB1."""
        return self.blob1_result.get("start_client_request_id")


def _ensure_required_predictions(predictions: dict[str, Any]) -> dict[str, Any]:
    """Ensure predictions have required fields with defaults if missing."""
    result = dict(predictions)

    # p_success is mandatory - default to 0.7 if not provided
    if "p_success" not in result:
        result["p_success"] = 0.7
        logger.warning("p_success not provided, defaulting to 0.7")

    # estimated_duration_minutes is mandatory per v5.4
    if "estimated_duration_minutes" not in result:
        result["estimated_duration_minutes"] = 5
        logger.warning("estimated_duration_minutes not provided, defaulting to 5")

    return result


def _submit_blob1(ctx: BlobContext) -> dict[str, Any]:
    """Submit BLOB1 (START) evaluation.

    Args:
        ctx: BlobContext with all required fields

    Returns:
        Result dict from _submit_evaluation_start
    """
    payload = {
        "start_client_request_id": ctx.start_client_request_id,
        "sprint_id": ctx.sprint_id,
        "agent_code": ctx.agent_name,
        "task_code": ctx.task_code,
        "predictions": _ensure_required_predictions(ctx.predictions),
        "schema_version": "5.4",
        "context": {
            "slug": ctx.slug,
            "wrapper": "skill_wrapper",
            "wrapper_version": "1.0",
        },
    }

    logger.debug("Submitting BLOB1 for skill %s: %s", ctx.slug, ctx.start_client_request_id)
    rail_result = _submit_evaluation_start_logic(payload)

    if isinstance(rail_result, Err):
        logger.error("BLOB1 submission failed (infrastructure): %s", rail_result.error)
        return {"success": False, "error": rail_result.error}

    result = rail_result.value
    if not result.get("success"):
        logger.error("BLOB1 submission failed: %s", result.get("error"))

    return result


def _submit_blob2(
    ctx: BlobContext,
    success: bool,
    duration_seconds: float,
    outcome_details: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Submit BLOB2 (END) evaluation.

    Args:
        ctx: BlobContext with all required fields
        success: Whether the skill execution succeeded
        duration_seconds: Actual execution duration
        outcome_details: Optional additional outcome details

    Returns:
        Result dict from _submit_evaluation_end
    """
    actual = 1 if success else 0

    outcome = {
        "status": "complete" if success else "failed",
        "duration_seconds": round(duration_seconds, 2),
        "slug": ctx.slug,
    }
    if outcome_details:
        outcome.update(outcome_details)

    payload = {
        "end_client_request_id": ctx.end_client_request_id,
        "start_client_request_id": ctx.start_client_request_id,
        "agent_code": ctx.agent_name,
        "actuals": {"actual": actual},
        "outcome": outcome,
        "schema_version": "5.4",
        "frankfurt_self_check": {
            "hedged_when_uncertain": True,
            "acknowledged_limitations": True,
            "would_bet_money": success,  # Only bet money if actually succeeded
        },
    }

    logger.debug("Submitting BLOB2 for skill %s: %s", ctx.slug, ctx.end_client_request_id)
    rail_result = _submit_evaluation_end_logic(payload)

    if isinstance(rail_result, Err):
        logger.error("BLOB2 submission failed (infrastructure): %s", rail_result.error)
        return {"success": False, "error": rail_result.error}

    result = rail_result.value
    if not result.get("success"):
        logger.error("BLOB2 submission failed: %s", result.get("error"))

    return result


def wrap_skill_invocation(
    slug: str,
    agent_name: str,
    task_code: str,
    sprint_id: int,
    execute_skill_fn: Callable[[], T],
    predictions: dict[str, Any] | None = None,
    outcome_extractor: Callable[[T], dict[str, Any]] | None = None,
) -> SkillInvocationResult:
    """Wrap a skill invocation with automatic BLOB1/BLOB2 submission.

    This function ensures the Two-Row Invariant is satisfied:
    - BLOB1 is submitted BEFORE the skill executes
    - BLOB2 is submitted AFTER the skill completes (success or failure)

    Args:
        slug: The skill being invoked (sdlc.agents.skills.slug, e.g. "fastapi-endpoint")
        agent_name: The agent performing the invocation (e.g., "developers")
        task_code: Task identifier (e.g., "SPRINT-014-TASK-001")
        sprint_id: Sprint number (integer, e.g., 14)
        execute_skill_fn: Zero-argument callable that executes the skill
        predictions: Optional predictions dict. Defaults to p_success=0.7, estimated_duration_minutes=5
        outcome_extractor: Optional function to extract outcome details from skill result

    Returns:
        SkillInvocationResult with skill_result, BLOB results, timing, and Brier score

    Example:
        result = wrap_skill_invocation(
            slug="fastapi-endpoint",
            agent_name="developers",
            task_code="TASK-001",
            sprint_id=14,
            execute_skill_fn=lambda: scaffold_skill_files(
                slug="fastapi-endpoint",
                templates=[...],
                params={...},
            ),
            predictions={"p_success": 0.85, "estimated_duration_minutes": 10},
        )

        if result.success:
            print(f"Skill completed. Brier score: {result.brier_score}")
    """
    # Create context
    ctx = BlobContext.create(
        agent_name=agent_name,
        task_code=task_code,
        sprint_id=sprint_id,
        slug=slug,
        predictions=predictions or {},
    )

    # Submit BLOB1 (START)
    blob1_result = _submit_blob1(ctx)

    if not blob1_result.get("success"):
        # If BLOB1 fails, we still execute the skill but log the issue
        logger.warning(
            "BLOB1 submission failed for skill %s, continuing with skill execution: %s",
            slug,
            blob1_result.get("error"),
        )

    # Execute the skill
    start_time = time.monotonic()
    skill_success = False
    skill_result: Any = None
    skill_error: str | None = None
    outcome_details: dict[str, Any] = {}

    try:
        skill_result = execute_skill_fn()

        # Determine success from result if it's a dict with success key
        if isinstance(skill_result, dict):
            skill_success = skill_result.get("success", True)
            if not skill_success:
                skill_error = skill_result.get("error")
        else:
            skill_success = True

        # Extract additional outcome details if extractor provided
        if outcome_extractor and skill_result is not None:
            try:
                outcome_details = outcome_extractor(skill_result)
            except Exception as e:
                logger.warning("outcome_extractor failed: %s", e)

    except Exception as e:
        skill_success = False
        skill_error = str(e)
        logger.exception("Skill execution failed for %s: %s", slug, e)

    duration_seconds = time.monotonic() - start_time

    # Submit BLOB2 (END)
    blob2_result = _submit_blob2(ctx, skill_success, duration_seconds, outcome_details)

    # Extract Brier score
    brier_score = blob2_result.get("brier_score")

    return SkillInvocationResult(
        success=skill_success,
        skill_result=skill_result,
        blob1_result=blob1_result,
        blob2_result=blob2_result,
        duration_seconds=duration_seconds,
        brier_score=brier_score,
        error=skill_error,
    )


async def wrap_skill_invocation_async(
    slug: str,
    agent_name: str,
    task_code: str,
    sprint_id: int,
    execute_skill_fn: Callable[[], T],
    predictions: dict[str, Any] | None = None,
    outcome_extractor: Callable[[T], dict[str, Any]] | None = None,
) -> SkillInvocationResult:
    """Async version of wrap_skill_invocation.

    Same as wrap_skill_invocation but can be awaited.
    Note: The underlying BLOB submission is synchronous, but this allows
    use in async contexts.

    See wrap_skill_invocation for full documentation.
    """
    # For now, just call the sync version
    # BLOB submission is synchronous anyway
    return wrap_skill_invocation(
        slug=slug,
        agent_name=agent_name,
        task_code=task_code,
        sprint_id=sprint_id,
        execute_skill_fn=execute_skill_fn,
        predictions=predictions,
        outcome_extractor=outcome_extractor,
    )


# Convenience decorator for simple skill functions
def with_blob_tracking(
    slug: str,
    agent_name: str,
    task_code: str,
    sprint_id: int,
    predictions: dict[str, Any] | None = None,
):
    """Decorator to wrap a skill function with BLOB tracking.

    Usage:
        @with_blob_tracking(
            slug="fastapi-endpoint",
            agent_name="developers",
            task_code="TASK-001",
            sprint_id=14,
            predictions={"p_success": 0.9, "estimated_duration_minutes": 3},
        )
        def my_skill_function():
            # Do skill work
            return {"success": True, "files_written": 5}

        result = my_skill_function()  # Returns SkillInvocationResult

    Args:
        slug: The skill being invoked (sdlc.agents.skills.slug)
        agent_name: The agent performing the invocation
        task_code: Task identifier
        sprint_id: Sprint number (integer)
        predictions: Optional predictions dict

    Returns:
        Decorator that wraps the function with BLOB tracking
    """

    def decorator(fn: Callable[[], T]) -> Callable[[], SkillInvocationResult]:
        def wrapper() -> SkillInvocationResult:
            return wrap_skill_invocation(
                slug=slug,
                agent_name=agent_name,
                task_code=task_code,
                sprint_id=sprint_id,
                execute_skill_fn=fn,
                predictions=predictions,
            )

        return wrapper

    return decorator
