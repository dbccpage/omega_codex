"""
--- yaml
title: primitives
file_name: primitives.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Handler Primitives

Provides the foundational types for command handling:
- CommandResult: Immutable result of command execution
- CommandHandler: Abstract base class for handlers

Handlers are responsible for:
1. Validating that a command can be executed
2. Loading required state (workflow, agents, etc.)
3. Executing the command logic
4. Returning a result

Handlers should NOT:
- Commit transactions (that's the dispatcher's job)
- Log events directly (domain events handle this)
- Call other handlers (use commands instead)
"""

from abc import ABC, abstractmethod
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import TYPE_CHECKING, Any, Dict, Generic, Optional, Type, TypeVar
from uuid import UUID

from ..commands.definitions import Command

if TYPE_CHECKING:
    from ..domain.aggregates.workflow_instance import WorkflowInstance

T = TypeVar("T", bound=Command)


@dataclass(frozen=True)
class CommandResult:
    """
    Immutable result of command execution.

    Attributes:
        success: Whether the command completed successfully
        command_id: ID of the executed command
        command_type: Type name of the command
        started_at: When execution began
        completed_at: When execution finished
        duration_ms: Execution time in milliseconds
        data: Optional result data (on success)
        error_code: Error classification (on failure)
        error_message: Human-readable error message (on failure)
        should_retry: Whether the command should be retried (on failure)
    """

    success: bool
    command_id: UUID
    command_type: str
    started_at: datetime
    completed_at: datetime
    duration_ms: int
    data: Optional[Dict[str, Any]] = None
    error_code: Optional[str] = None
    error_message: Optional[str] = None
    should_retry: bool = False

    @classmethod
    def ok(
        cls,
        command: Command,
        started_at: datetime,
        data: Optional[Dict[str, Any]] = None,
    ) -> "CommandResult":
        """Create a successful result."""
        completed_at = datetime.now(timezone.utc)
        return cls(
            success=True,
            command_id=command.command_id,
            command_type=command.command_type,
            started_at=started_at,
            completed_at=completed_at,
            duration_ms=int((completed_at - started_at).total_seconds() * 1000),
            data=data,
        )

    @classmethod
    def fail(
        cls,
        command: Command,
        started_at: datetime,
        error_code: str,
        error_message: str,
        should_retry: bool = True,
    ) -> "CommandResult":
        """Create a failed result."""
        completed_at = datetime.now(timezone.utc)
        return cls(
            success=False,
            command_id=command.command_id,
            command_type=command.command_type,
            started_at=started_at,
            completed_at=completed_at,
            duration_ms=int((completed_at - started_at).total_seconds() * 1000),
            error_code=error_code,
            error_message=error_message,
            should_retry=should_retry,
        )


class CommandHandler(ABC, Generic[T]):
    """
    Abstract base class for command handlers.

    Each handler processes exactly one command type.
    Subclasses must implement:
        - command_type: The Command class this handler processes
        - handle: The command execution logic

    Optional override:
        - validate: Custom validation before execution
    """

    @property
    @abstractmethod
    def command_type(self) -> Type[T]:
        """Return the command type this handler processes."""
        ...

    @abstractmethod
    async def handle(self, command: T, workflow: "WorkflowInstance") -> CommandResult:
        """
        Execute the command.

        Args:
            command: The command to execute
            workflow: The workflow instance (loaded by dispatcher)

        Returns:
            CommandResult indicating success or failure
        """
        ...

    async def validate(self, command: T, workflow: "WorkflowInstance") -> Optional[str]:
        """
        Validate the command can be executed.

        Returns None if valid, error message if invalid.
        Override in subclasses for custom validation.
        """
        return None
