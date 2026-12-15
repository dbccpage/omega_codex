"""
--- yaml
title: execute_handler
file_name: execute_handler.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/dispatch/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Execute Work Item Handler with Dispatch Integration

Integrates the multi-tier dispatch system with the workflow command handler.
Converts ExecuteWorkItem commands to ExecutionRequests and routes through Governor.

Sprint 028: STORY-028-006, STORY-028-007
"""

import logging
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any
from uuid import UUID

from ..commands.definitions import Command
from ..domain.aggregates.workflow_instance import WorkflowInstance
from ..handlers.primitives import CommandHandler, CommandResult
from .governor import GovernorAgent, get_governor
from .types import ExecutionRequest, ExecutionResult, ExecutionTier

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class ExecuteWithDispatch(Command):
    """Command to execute a unit of work using the dispatch system.

    This command wraps a UOW execution request and routes it through
    the Governor for tier selection.
    """

    command_type: str = field(default="ExecuteWithDispatch", init=False)
    uow_id: UUID = field(default_factory=lambda: UUID(int=0))
    task_type: str = ""
    task_payload: dict[str, Any] = field(default_factory=dict)
    preferred_tier: ExecutionTier | None = None
    context: dict[str, Any] = field(default_factory=dict)


class ExecuteWithDispatchHandler(CommandHandler):
    """Handler for dispatch-routed execution commands.

    Converts ExecuteWithDispatch commands to ExecutionRequests,
    routes through Governor, and returns results to workflow.
    """

    command_type = ExecuteWithDispatch

    def __init__(self, governor: GovernorAgent | None = None) -> None:
        """Initialize handler with optional custom governor."""
        self._governor = governor or get_governor()

    async def validate(
        self,
        command: Command,
        workflow: WorkflowInstance,
    ) -> str | None:
        """Validate the execution command.

        Returns:
            Error message if invalid, None if valid.
        """
        if not isinstance(command, ExecuteWithDispatch):
            return f"Expected ExecuteWithDispatch, got {type(command).__name__}"

        if not command.task_type:
            return "task_type is required"

        return None

    async def handle(
        self,
        command: Command,
        workflow: WorkflowInstance,
    ) -> CommandResult:
        """Execute the work item through the dispatch system."""
        started_at = datetime.now(timezone.utc)

        if not isinstance(command, ExecuteWithDispatch):
            return CommandResult.fail(
                command,
                started_at,
                "INVALID_COMMAND",
                f"Expected ExecuteWithDispatch, got {type(command).__name__}",
                should_retry=False,
            )

        # Create ExecutionRequest from command
        request = ExecutionRequest(
            uow_id=command.uow_id,
            task_type=command.task_type,
            task_payload=command.task_payload,
            preferred_tier=command.preferred_tier,
            context=command.context,
        )

        logger.info(f"Dispatching execution: {request.task_type} for UOW {request.uow_id}")

        # Route and execute through Governor
        result = await self._governor.route_and_execute(request)

        # Update workflow state if applicable
        if result.success:
            # Record execution in workflow (if UOW tracking exists)
            logger.info(
                f"Execution completed: tier={result.tier_used.value}, "
                f"tokens={result.tokens_consumed}, time={result.execution_time_ms}ms"
            )

            return CommandResult.ok(
                command,
                started_at,
                {
                    "success": True,
                    "outcome": result.outcome,
                    "execution_metadata": result.to_metrics_dict(),
                },
            )
        else:
            logger.warning(f"Execution failed: {result.error_message}, retries={result.retry_count}")

            return CommandResult.fail(
                command,
                started_at,
                "EXECUTION_FAILED",
                result.error_message or "Unknown error",
                should_retry=result.retry_count < 3,  # Allow retry if under limit
            )


class DispatchBatchHandler:
    """Handler for batch execution of multiple work items.

    Not a CommandHandler - used directly for bulk operations.
    """

    def __init__(self, governor: GovernorAgent | None = None) -> None:
        self._governor = governor or get_governor()

    async def execute_batch(
        self,
        items: list[dict[str, Any]],
    ) -> list[ExecutionResult]:
        """Execute multiple work items in batch.

        Args:
            items: List of dicts with {uow_id, task_type, task_payload, ...}

        Returns:
            List of ExecutionResults in same order
        """
        requests = [
            ExecutionRequest(
                uow_id=UUID(item["uow_id"]) if isinstance(item.get("uow_id"), str) else item.get("uow_id", UUID(int=0)),
                task_type=item["task_type"],
                task_payload=item.get("task_payload", {}),
                preferred_tier=item.get("preferred_tier"),
                context=item.get("context", {}),
            )
            for item in items
        ]

        return await self._governor.execute_batch(requests)


def register_dispatch_handlers() -> list[CommandHandler]:
    """Get dispatch-aware handlers for registration.

    Returns:
        List of handlers to register with dispatcher.
    """
    return [ExecuteWithDispatchHandler()]
