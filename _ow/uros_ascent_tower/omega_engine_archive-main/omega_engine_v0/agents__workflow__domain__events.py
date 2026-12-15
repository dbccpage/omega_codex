"""
--- yaml
title: events
file_name: events.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/domain/
status: Goo
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Domain Events

Events that represent state changes in the domain.
All events are immutable and timestamped.
"""

from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, Optional
from uuid import UUID, uuid4

from .value_objects import EvalPhase, WorkflowState


@dataclass(frozen=True)
class DomainEvent:
    """Base class for all domain events."""

    event_id: UUID = field(default_factory=uuid4)
    occurred_at: datetime = field(default_factory=lambda: datetime.now(timezone.utc))

    @property
    def event_type(self) -> str:
        return self.__class__.__name__

    def to_payload(self) -> Dict[str, Any]:
        """Convert to JSON-serializable payload."""
        result = {}
        for key, value in self.__dict__.items():
            if key in ("event_id", "occurred_at"):
                continue
            if isinstance(value, UUID):
                result[key] = str(value)
            elif isinstance(value, datetime):
                result[key] = value.isoformat()
            elif hasattr(value, "value"):  # Enum or value object
                result[key] = value.value if hasattr(value, "value") else str(value)
            else:
                result[key] = value
        return result


# ============================================================
# Workflow Events
# ============================================================


@dataclass(frozen=True)
class WorkflowCreated(DomainEvent):
    """Workflow instance was created."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow created
    wf_type: str = ""
    sprint_number: str = ""
    orchestrator_id: Optional[UUID] = None


@dataclass(frozen=True)
class WorkflowStarted(DomainEvent):
    """Workflow execution has started."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow started
    orchestrator_id: UUID = field(kw_only=True)  # Required - orchestrating agent


@dataclass(frozen=True)
class StateTransitioned(DomainEvent):
    """Workflow transitioned to a new state."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow transitioned
    from_state: WorkflowState = WorkflowState.PENDING
    to_state: WorkflowState = WorkflowState.PENDING
    reason: Optional[str] = None


@dataclass(frozen=True)
class WorkflowCompleted(DomainEvent):
    """Workflow completed successfully."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow completed
    duration_seconds: float = 0.0
    agents_used: int = 0
    evals_collected: int = 0


@dataclass(frozen=True)
class WorkflowFailed(DomainEvent):
    """Workflow failed."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow failed
    error_code: str = ""
    error_message: str = ""
    failed_at_state: WorkflowState = WorkflowState.PENDING


# ============================================================
# Command Events
# ============================================================


@dataclass(frozen=True)
class CommandEnqueued(DomainEvent):
    """Command was added to queue."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    command_id: UUID = field(kw_only=True)  # Required - command enqueued
    command_type: str = ""
    target_agent_id: Optional[UUID] = None


@dataclass(frozen=True)
class CommandDispatched(DomainEvent):
    """Command was dispatched for execution."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    command_id: UUID = field(kw_only=True)  # Required - command dispatched
    command_type: str = ""
    attempt_number: int = 1


@dataclass(frozen=True)
class CommandCompleted(DomainEvent):
    """Command completed successfully."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    command_id: UUID = field(kw_only=True)  # Required - command completed
    command_type: str = ""
    duration_ms: int = 0


@dataclass(frozen=True)
class CommandFailed(DomainEvent):
    """Command execution failed."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    command_id: UUID = field(kw_only=True)  # Required - command failed
    command_type: str = ""
    error_code: str = ""
    error_message: str = ""
    will_retry: bool = False


# ============================================================
# Agent Events
# ============================================================


@dataclass(frozen=True)
class AgentSpawned(DomainEvent):
    """Agent was spawned for work."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    agent_id: UUID = field(kw_only=True)  # Required - agent spawned
    agent_name: str = ""
    agent_role: str = ""
    spawn_request_id: UUID = field(kw_only=True)  # Required - spawn request


@dataclass(frozen=True)
class AgentMatchFound(DomainEvent):
    """Best matching agent was found for requirements."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    spawn_request_id: UUID = field(kw_only=True)  # Required - request matched
    matched_agent_id: UUID = field(kw_only=True)  # Required - agent matched
    match_score: float = 0.0
    capability_score: float = 0.0
    tool_score: float = 0.0


@dataclass(frozen=True)
class AgentWorkAssigned(DomainEvent):
    """Work was assigned to an agent."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    agent_id: UUID = field(kw_only=True)  # Required - agent assigned
    uow_id: UUID = field(kw_only=True)  # Required - work assigned
    work_item_count: int = 0


@dataclass(frozen=True)
class AgentDespawned(DomainEvent):
    """Agent was despawned (completed or terminated)."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    agent_id: UUID = field(kw_only=True)  # Required - agent despawned
    agent_name: str = ""
    reason: str = ""  # "completed", "failed", "timeout", "terminated"
    duration_seconds: float = 0.0
    work_items_completed: int = 0


# ============================================================
# Unit of Work Events
# ============================================================


@dataclass(frozen=True)
class UOWCreated(DomainEvent):
    """Unit of Work was created."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    uow_id: UUID = field(kw_only=True)  # Required - UoW created
    objective_key: str = ""
    work_item_count: int = 0


@dataclass(frozen=True)
class UOWAssigned(DomainEvent):
    """Unit of Work was assigned to an agent."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    uow_id: UUID = field(kw_only=True)  # Required - UoW assigned
    agent_id: UUID = field(kw_only=True)  # Required - agent assigned
    agent_role: str = ""


@dataclass(frozen=True)
class UOWCompleted(DomainEvent):
    """Unit of Work was completed."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    uow_id: UUID = field(kw_only=True)  # Required - UoW completed
    agent_id: Optional[UUID] = None
    items_completed: int = 0


# ============================================================
# Evaluation Events
# ============================================================


@dataclass(frozen=True)
class EvalSubmitted(DomainEvent):
    """Evaluation was submitted by agent."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    submission_id: UUID = field(kw_only=True)  # Required - submission ID
    agent_id: UUID = field(kw_only=True)  # Required - submitting agent
    eval_phase: EvalPhase = EvalPhase.ACTIVATION
    template_id: Optional[UUID] = None


@dataclass(frozen=True)
class EvalValidated(DomainEvent):
    """Evaluation passed validation."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    submission_id: UUID = field(kw_only=True)  # Required - submission validated
    agent_id: UUID = field(kw_only=True)  # Required - agent validated
    is_valid: bool = False
    validation_errors: Optional[Dict[str, Any]] = None


@dataclass(frozen=True)
class EvalWritten(DomainEvent):
    """Evaluation was written to database."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    submission_id: UUID = field(kw_only=True)  # Required - submission written
    target_table: str = ""
    target_eval_id: UUID = field(kw_only=True)  # Required - database eval ID


# ============================================================
# Daily Work Events
# ============================================================


@dataclass(frozen=True)
class DailyWorkItemCreated(DomainEvent):
    """Daily work item was created."""

    item_id: UUID = field(kw_only=True)  # Required - work item created
    title: str = ""
    source_type: str = ""


@dataclass(frozen=True)
class DailyWorkBundled(DomainEvent):
    """Daily work items were bundled into a sprint."""

    instance_id: UUID = field(kw_only=True)  # Required - workflow instance
    sprint_number: str = ""
    item_count: int = 0
    item_ids: tuple = ()
