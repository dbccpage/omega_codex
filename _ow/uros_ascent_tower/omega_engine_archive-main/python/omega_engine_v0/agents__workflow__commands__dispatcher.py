"""
--- yaml
title: dispatcher
file_name: dispatcher.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/commands/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Command Dispatcher

Dispatches commands to appropriate handlers.
Handles idempotency, transaction management, and error handling.
"""

from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Protocol
from uuid import UUID

import structlog

from ..domain.aggregates.workflow_instance import WorkflowInstance
from ..domain.events import DomainEvent
from ..domain.value_objects import CommandStatus
from ..handlers.primitives import CommandHandler, CommandResult
from .definitions import Command

logger = structlog.get_logger()


# ============================================================
# Repository Protocols (for type hints)
# ============================================================


class WorkflowRepository(Protocol):
    """Protocol for workflow persistence."""

    async def get_by_id(self, instance_id: UUID) -> Optional[WorkflowInstance]: ...

    async def save(self, workflow: WorkflowInstance) -> None: ...


class CommandRepository(Protocol):
    """Protocol for command persistence."""

    async def get_by_idempotency_key(self, key: str) -> Optional[Any]: ...

    async def mark_dispatched(self, command_id: UUID) -> None: ...

    async def mark_completed(self, command_id: UUID, result: Optional[Dict[str, Any]]) -> None: ...

    async def mark_failed(
        self,
        command_id: UUID,
        error_code: str,
        error_message: str,
        should_retry: bool,
    ) -> None: ...


class EventStore(Protocol):
    """Protocol for event persistence."""

    async def append_events(
        self,
        instance_id: UUID,
        events: List[DomainEvent],
        causation_id: Optional[UUID] = None,
    ) -> None: ...


class CommandDispatcher:
    """
    Dispatches commands to appropriate handlers.

    Responsibilities:
    - Handler registration and lookup
    - Idempotency checking
    - Transaction management
    - Error handling and retry logic
    """

    def __init__(
        self,
        workflow_repo: WorkflowRepository,
        command_repo: CommandRepository,
        event_store: EventStore,
    ):
        self.workflow_repo = workflow_repo
        self.command_repo = command_repo
        self.event_store = event_store
        self._handlers: Dict[str, CommandHandler] = {}

    def register(self, handler: CommandHandler) -> None:
        """Register a handler for its command type."""
        cmd_type = handler.command_type.__name__
        if cmd_type in self._handlers:
            raise ValueError(f"Handler already registered for {cmd_type}")
        self._handlers[cmd_type] = handler
        logger.info("handler_registered", command_type=cmd_type)

    def get_handler(self, command_type: str) -> Optional[CommandHandler]:
        """Get handler for command type."""
        return self._handlers.get(command_type)

    async def dispatch(self, command: Command) -> CommandResult:
        """
        Dispatch a command for execution.

        Flow:
        1. Check idempotency (skip if already completed)
        2. Load workflow
        3. Validate command
        4. Execute handler
        5. Persist events
        6. Update command status
        """
        started_at = datetime.now(timezone.utc)

        log = logger.bind(
            command_id=str(command.command_id),
            command_type=command.command_type,
            instance_id=str(command.instance_id),
        )

        try:
            # 1. Check idempotency
            existing = await self.command_repo.get_by_idempotency_key(command.idempotency_key)
            if existing and existing.get("status") == CommandStatus.COMPLETED.value:
                log.info("command_skipped_idempotent")
                return CommandResult.ok(command, started_at, {"skipped": True})

            # 2. Get handler
            handler = self.get_handler(command.command_type)
            if handler is None:
                return CommandResult.fail(
                    command,
                    started_at,
                    "UNKNOWN_COMMAND",
                    f"No handler for {command.command_type}",
                    should_retry=False,
                )

            # 3. Load workflow
            workflow = await self.workflow_repo.get_by_id(command.instance_id)
            if workflow is None:
                return CommandResult.fail(
                    command,
                    started_at,
                    "WORKFLOW_NOT_FOUND",
                    f"Workflow {command.instance_id} not found",
                    should_retry=False,
                )

            # 4. Validate
            validation_error = await handler.validate(command, workflow)
            if validation_error:
                return CommandResult.fail(
                    command,
                    started_at,
                    "VALIDATION_FAILED",
                    validation_error,
                    should_retry=False,
                )

            # 5. Mark dispatched
            await self.command_repo.mark_dispatched(command.command_id)

            # 6. Execute handler
            log.info("command_executing")
            result = await handler.handle(command, workflow)

            # 7. Persist events from workflow
            if workflow.has_pending_events():
                events = workflow.collect_events()
                await self.event_store.append_events(
                    command.instance_id,
                    events,
                    causation_id=command.command_id,
                )

            # 8. Save workflow state
            await self.workflow_repo.save(workflow)

            # 9. Update command status
            if result.success:
                await self.command_repo.mark_completed(
                    command.command_id,
                    result.data,
                )
                # TODO: Calibration issue - log 'command_completed' occurs immediately
                # after mark_completed() without awaiting DB transaction commit.
                # If mark_completed() doesn't actually commit, this log is premature.
                log.info("command_completed", duration_ms=result.duration_ms)
            else:
                await self.command_repo.mark_failed(
                    command.command_id,
                    result.error_code or "UNKNOWN",
                    result.error_message or "Unknown error",
                    result.should_retry,
                )
                log.warning(
                    "command_failed",
                    error_code=result.error_code,
                    will_retry=result.should_retry,
                )

            return result

        except Exception as e:
            log.exception("command_error")
            return CommandResult.fail(
                command,
                started_at,
                "INTERNAL_ERROR",
                str(e),
                should_retry=True,
            )
