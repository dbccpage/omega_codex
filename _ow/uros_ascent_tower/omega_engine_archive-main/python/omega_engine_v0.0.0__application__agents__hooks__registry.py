"""
--- yaml
title: registry
file_name: registry.py
file_location: ~/anomalon/anomalon_kernel/agents/hooks/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Hook Registry for Agent Lifecycle Events.

Sprint 046 - STORY-046-003: Centralized hook execution for auto-BLOB enforcement.

Provides automatic BLOB submission when agents start and complete their work.
Hooks are registered per-agent via the agents.hook_assignments table and
triggered by the Task tool at agent lifecycle boundaries.

Architecture:
    HookRegistry.trigger(hook_type, context)
    └── Checks hook_assignments for agent
        └── Executes matching hooks (AgentStart → BLOB1, AgentComplete → BLOB2)
        └── Respects skip_fast_agents threshold

Usage:
    registry = get_hook_registry()

    # At agent start
    await registry.trigger("AgentStart", AgentContext(
        agent_name="developers",
        session_id="abc123",
        task_description="Fix bug in parser",
        sprint_id=46,
    ))

    # At agent complete
    await registry.trigger("AgentComplete", AgentContext(
        agent_name="developers",
        session_id="abc123",
        start_request_id="uuid...",
        success=True,
        duration_minutes=15,
    ))
"""

import logging
import uuid
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Any, Literal

from pydantic import Field
from pydantic_settings import BaseSettings, SettingsConfigDict

from anomalon_kernel.domain import Err

from ..database import get_db_pool, is_database_available
from ..handlers.evaluation_handlers import (
    _submit_evaluation_end_logic,
    _submit_evaluation_start_logic,
)

logger = logging.getLogger(__name__)

# Hook types that trigger BLOB submission
HookType = Literal["AgentStart", "AgentComplete", "PreToolCall", "PostToolCall", "Stop", "Custom", "Notification"]


@dataclass
class AgentContext:
    """Context for agent lifecycle events.

    For AgentStart:
        - agent_name: Name of the agent being activated
        - session_id: Current session identifier
        - task_description: Description of the agent's task
        - sprint_id: Current sprint number

    For AgentComplete:
        - agent_name: Name of the agent completing
        - session_id: Current session identifier
        - start_request_id: UUID from BLOB1 submission
        - success: Whether the agent completed successfully
        - duration_minutes: How long the agent took
    """

    agent_name: str
    session_id: str | None = None
    task_description: str | None = None
    sprint_id: int | None = None
    start_request_id: str | None = None
    success: bool = True
    duration_minutes: int | None = None
    metadata: dict[str, Any] = field(default_factory=dict)


class HookRegistrySettings(BaseSettings):
    """Settings for HookRegistry behavior."""

    model_config = SettingsConfigDict(
        env_file=".env",
        env_file_encoding="utf-8",
        extra="ignore",
        env_prefix="HOOK_",
    )

    # Skip BLOB enforcement for fast agents (under this threshold in minutes)
    skip_fast_agents_threshold: int = Field(
        default=0,
        description="Skip auto-BLOB for agents expected to complete under N minutes. 0 = enforce for all.",
    )

    # Default probability prediction for auto-BLOB
    default_p_success: float = Field(
        default=0.75,
        description="Default p_success prediction for auto-BLOB1",
    )

    # Default estimated duration for auto-BLOB
    default_estimated_duration: int = Field(
        default=15,
        description="Default estimated_duration_minutes for auto-BLOB1",
    )

    # Enable/disable auto-BLOB globally
    auto_blob_enabled: bool = Field(
        default=True,
        description="Enable automatic BLOB submission",
    )


@dataclass
class HookAssignment:
    """Hook assignment from database."""

    assignment_id: str
    hook_id: str
    hook_name: str
    hook_type: str
    agent_name: str
    session_id: str | None
    priority: int
    config: dict[str, Any] | None
    is_active: bool


class HookRegistry:
    """Registry for managing and triggering agent lifecycle hooks.

    Checks agents.hook_assignments for registered hooks and executes
    them when trigger() is called with matching hook_type.
    """

    def __init__(self, settings: HookRegistrySettings | None = None):
        """Initialize registry with optional settings override."""
        self._settings = settings or HookRegistrySettings()
        self._cache: dict[str, list[HookAssignment]] = {}
        self._cache_ttl: dict[str, float] = {}

    async def _get_hook_assignments(self, agent_name: str, hook_type: str) -> list[HookAssignment]:
        """Get hook assignments for an agent and hook type.

        Queries agents.hook_assignments joined with hook_definitions
        to find active hooks for this agent.
        """
        if not is_database_available():
            logger.debug("Database unavailable, no hook assignments returned")
            return []

        try:
            pool = await get_db_pool()
            async with pool.acquire() as conn:
                rows = await conn.fetch(
                    """
                    SELECT
                        ha.assignment_id::text,
                        ha.hook_id::text,
                        hd.name as hook_name,
                        hd.hook_type::text,
                        ha.agent_name,
                        ha.session_id,
                        ha.priority,
                        ha.config,
                        ha.is_active
                    FROM agents.hook_assignments ha
                    JOIN agents.hook_definitions hd ON ha.hook_id = hd.hook_id
                    WHERE ha.agent_name = $1
                      AND hd.hook_type = $2::agents.hook_type
                      AND ha.is_active = true
                      AND hd.is_active = true
                      AND (ha.expires_at IS NULL OR ha.expires_at > NOW())
                    ORDER BY ha.priority, hd.execution_order
                    """,
                    agent_name,
                    hook_type,
                )

                return [
                    HookAssignment(
                        assignment_id=row["assignment_id"],
                        hook_id=row["hook_id"],
                        hook_name=row["hook_name"],
                        hook_type=row["hook_type"],
                        agent_name=row["agent_name"],
                        session_id=row["session_id"],
                        priority=row["priority"],
                        config=row["config"],
                        is_active=row["is_active"],
                    )
                    for row in rows
                ]

        except Exception as e:
            logger.warning("Failed to get hook assignments: %s", e)
            return []

    async def trigger(self, hook_type: HookType, context: AgentContext) -> dict[str, Any]:
        """Trigger hooks for an agent lifecycle event.

        Args:
            hook_type: Type of hook to trigger (AgentStart, AgentComplete, etc.)
            context: Agent context with event details

        Returns:
            Result dict with status and any hook execution results.
        """
        if not self._settings.auto_blob_enabled:
            return {"status": "skipped", "reason": "auto_blob_disabled"}

        # Get hook assignments for this agent and hook type
        assignments = await self._get_hook_assignments(context.agent_name, hook_type)

        if not assignments:
            logger.debug(
                "No %s hooks registered for agent %s",
                hook_type,
                context.agent_name,
            )
            return {"status": "no_hooks", "agent_name": context.agent_name}

        results = []

        for assignment in assignments:
            try:
                result = await self._execute_hook(assignment, context)
                results.append(result)
            except Exception as e:
                logger.error(
                    "Hook execution failed: %s (%s): %s",
                    assignment.hook_name,
                    context.agent_name,
                    e,
                )
                results.append({"hook_name": assignment.hook_name, "error": str(e)})

        return {
            "status": "executed",
            "hook_type": hook_type,
            "agent_name": context.agent_name,
            "hooks_executed": len(results),
            "results": results,
        }

    async def _execute_hook(
        self,
        assignment: HookAssignment,
        context: AgentContext,
    ) -> dict[str, Any]:
        """Execute a single hook assignment.

        For BLOB hooks (agent_start_blob, agent_complete_blob), this calls
        the appropriate evaluation handler to submit BLOB1 or BLOB2.
        """
        hook_name = assignment.hook_name

        if hook_name == "agent_start_blob":
            return await self._execute_blob_start(assignment, context)
        elif hook_name == "agent_complete_blob":
            return await self._execute_blob_end(assignment, context)
        else:
            # Custom hooks could be added here
            logger.debug("Unknown hook: %s", hook_name)
            return {"hook_name": hook_name, "status": "unknown_hook"}

    async def _execute_blob_start(
        self,
        assignment: HookAssignment,
        context: AgentContext,
    ) -> dict[str, Any]:
        """Execute agent_start_blob hook (auto-BLOB1 submission).

        Creates and submits BLOB1 evaluation with default predictions.
        """
        # Check skip threshold
        estimated_duration = self._settings.default_estimated_duration
        if (
            self._settings.skip_fast_agents_threshold > 0
            and estimated_duration < self._settings.skip_fast_agents_threshold
        ):
            return {
                "hook_name": assignment.hook_name,
                "status": "skipped",
                "reason": f"fast_agent (< {self._settings.skip_fast_agents_threshold} min)",
            }

        # Generate start request ID
        start_request_id = str(uuid.uuid4())

        # Build BLOB1 payload
        payload: dict[str, Any] = {
            "start_client_request_id": start_request_id,
            "sprint_id": context.sprint_id or 0,
            "agent_code": context.agent_name,
            "task_code": (context.task_description or "auto_task")[:50],
            "predictions": {
                "p_success": self._settings.default_p_success,
                "estimated_duration_minutes": estimated_duration,
            },
            "context": {
                "session_id": context.session_id,
                "auto_blob": True,
                "hook_assignment_id": assignment.assignment_id,
            },
        }

        # Apply hook config overrides if present
        if assignment.config:
            if "predictions" in assignment.config:
                payload["predictions"].update(assignment.config["predictions"])

        # Submit BLOB1
        rail_result = _submit_evaluation_start_logic(payload)

        if isinstance(rail_result, Err):
            logger.error("Auto-BLOB1 infrastructure failure for %s: %s", context.agent_name, rail_result.error)
            return {
                "hook_name": assignment.hook_name,
                "status": "failed",
                "start_request_id": start_request_id,
                "error": rail_result.error,
            }

        result = rail_result.value
        logger.info(
            "Auto-BLOB1 for %s: success=%s, eval_id=%s",
            context.agent_name,
            result.get("success"),
            result.get("evaluation_id"),
        )

        return {
            "hook_name": assignment.hook_name,
            "status": "submitted" if result.get("success") else "failed",
            "start_request_id": start_request_id,
            "evaluation_id": result.get("evaluation_id"),
            "error": result.get("error"),
        }

    async def _execute_blob_end(
        self,
        assignment: HookAssignment,
        context: AgentContext,
    ) -> dict[str, Any]:
        """Execute agent_complete_blob hook (auto-BLOB2 submission).

        Submits BLOB2 evaluation with actual results.
        """
        if not context.start_request_id:
            return {
                "hook_name": assignment.hook_name,
                "status": "skipped",
                "reason": "no_start_request_id",
            }

        # Build BLOB2 payload
        payload = {
            "end_client_request_id": str(uuid.uuid4()),
            "start_client_request_id": context.start_request_id,
            "agent_code": context.agent_name,
            "actuals": {
                "actual": 1 if context.success else 0,
                "actual_duration_minutes": context.duration_minutes,
            },
            "outcome": {
                "status": "complete" if context.success else "failed",
            },
            "frankfurt_self_check": None,
        }

        # Submit BLOB2
        rail_result = _submit_evaluation_end_logic(payload)

        if isinstance(rail_result, Err):
            logger.error("Auto-BLOB2 infrastructure failure for %s: %s", context.agent_name, rail_result.error)
            return {
                "hook_name": assignment.hook_name,
                "status": "failed",
                "error": rail_result.error,
            }

        result = rail_result.value
        logger.info(
            "Auto-BLOB2 for %s: success=%s, brier=%.4f",
            context.agent_name,
            result.get("success"),
            result.get("brier_score", 0.0),
        )

        return {
            "hook_name": assignment.hook_name,
            "status": "submitted" if result.get("success") else "failed",
            "evaluation_id": result.get("evaluation_id"),
            "brier_score": result.get("brier_score"),
            "error": result.get("error"),
        }


# Singleton instance
_hook_registry: HookRegistry | None = None


@lru_cache(maxsize=1)
def get_hook_registry() -> HookRegistry:
    """Get the singleton HookRegistry instance."""
    return HookRegistry()


# Convenience function for triggering hooks
async def trigger_agent_start(
    agent_name: str,
    session_id: str | None = None,
    task_description: str | None = None,
    sprint_id: int | None = None,
) -> dict[str, Any]:
    """Convenience function to trigger AgentStart hooks.

    Returns the start_request_id if BLOB1 was submitted successfully,
    which should be passed to trigger_agent_complete later.
    """
    context = AgentContext(
        agent_name=agent_name,
        session_id=session_id,
        task_description=task_description,
        sprint_id=sprint_id,
    )

    result = await get_hook_registry().trigger("AgentStart", context)

    # Extract start_request_id if present
    if result.get("status") == "executed" and result.get("results"):
        for hook_result in result["results"]:
            if hook_result.get("start_request_id"):
                result["start_request_id"] = hook_result["start_request_id"]
                break

    return result


async def trigger_agent_complete(
    agent_name: str,
    start_request_id: str | None = None,
    session_id: str | None = None,
    success: bool = True,
    duration_minutes: int | None = None,
) -> dict[str, Any]:
    """Convenience function to trigger AgentComplete hooks."""
    context = AgentContext(
        agent_name=agent_name,
        session_id=session_id,
        start_request_id=start_request_id,
        success=success,
        duration_minutes=duration_minutes,
    )

    return await get_hook_registry().trigger("AgentComplete", context)
