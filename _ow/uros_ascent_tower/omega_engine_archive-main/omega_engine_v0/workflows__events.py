"""
--- yaml
title: events
file_name: events.py
file_location: ~/anomalon/anomalon_kernel/domain/workflow/
status: Mature
invariance_level: Tier 3
logic_system: Category Theory / DDD
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any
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

    def to_payload(self) -> dict[str, Any]:
        """Convert to JSON-serializable payload."""
        result: dict[str, Any] = {}
        for key, value in self.__dict__.items():
            if key in ("event_id", "occurred_at"):
                continue
            if isinstance(value, UUID):
                result[key] = str(value)
            elif isinstance(value, datetime):
                result[key] = value.isoformat()
            elif hasattr(value, "value"):
                result[key] = value.value if hasattr(value, "value") else str(value)
            else:
                result[key] = value
        return result

@dataclass(frozen=True)
class WorkflowCreated(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    wf_type: str = ""
    sprint_number: str = ""
    orchestrator_id: UUID | None = None

@dataclass(frozen=True)
class WorkflowStarted(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    orchestrator_id: UUID = field(kw_only=True)

@dataclass(frozen=True)
class StateTransitioned(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    from_state: WorkflowState = WorkflowState.PENDING
    to_state: WorkflowState = WorkflowState.PENDING
    reason: str | None = None

@dataclass(frozen=True)
class WorkflowCompleted(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    duration_seconds: float = 0.0
    agents_used: int = 0
    evals_collected: int = 0

@dataclass(frozen=True)
class WorkflowFailed(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    error_code: str = ""
    error_message: str = ""
    failed_at_state: WorkflowState = WorkflowState.PENDING

@dataclass(frozen=True)
class CommandEnqueued(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    command_id: UUID = field(kw_only=True)
    command_type: str = ""
    target_agent_id: UUID | None = None

@dataclass(frozen=True)
class CommandDispatched(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    command_id: UUID = field(kw_only=True)
    command_type: str = ""
    attempt_number: int = 1

@dataclass(frozen=True)
class CommandCompleted(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    command_id: UUID = field(kw_only=True)
    command_type: str = ""
    duration_ms: int = 0

@dataclass(frozen=True)
class CommandFailed(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    command_id: UUID = field(kw_only=True)
    command_type: str = ""
    error_code: str = ""
    error_message: str = ""
    will_retry: bool = False

@dataclass(frozen=True)
class AgentSpawned(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    agent_id: UUID = field(kw_only=True)
    agent_name: str = ""
    agent_role: str = ""
    spawn_request_id: UUID = field(kw_only=True)

@dataclass(frozen=True)
class AgentMatchFound(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    spawn_request_id: UUID = field(kw_only=True)
    matched_agent_id: UUID = field(kw_only=True)
    match_score: float = 0.0
    capability_score: float = 0.0
    tool_score: float = 0.0

@dataclass(frozen=True)
class AgentWorkAssigned(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    agent_id: UUID = field(kw_only=True)
    uow_id: UUID = field(kw_only=True)
    work_item_count: int = 0

@dataclass(frozen=True)
class UOWCreated(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    uow_id: UUID = field(kw_only=True)
    objective_key: str = ""
    work_item_count: int = 0

@dataclass(frozen=True)
class UOWAssigned(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    uow_id: UUID = field(kw_only=True)
    agent_id: UUID = field(kw_only=True)
    agent_role: str = ""

@dataclass(frozen=True)
class UOWCompleted(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    uow_id: UUID = field(kw_only=True)
    agent_id: UUID | None = None
    items_completed: int = 0

@dataclass(frozen=True)
class EvalSubmitted(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    submission_id: UUID = field(kw_only=True)
    agent_id: UUID = field(kw_only=True)
    eval_phase: EvalPhase = EvalPhase.ACTIVATION
    template_id: UUID | None = None

@dataclass(frozen=True)
class EvalValidated(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    submission_id: UUID = field(kw_only=True)
    agent_id: UUID = field(kw_only=True)
    is_valid: bool = False
    validation_errors: dict[str, Any | None] = None

@dataclass(frozen=True)
class EvalWritten(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    submission_id: UUID = field(kw_only=True)
    target_table: str = ""
    target_eval_id: UUID = field(kw_only=True)

@dataclass(frozen=True)
class DailyWorkItemCreated(DomainEvent):
    item_id: UUID = field(kw_only=True)
    title: str = ""
    source_type: str = ""

@dataclass(frozen=True)
class DailyWorkBundled(DomainEvent):
    instance_id: UUID = field(kw_only=True)
    sprint_number: str = ""
    item_count: int = 0
    item_ids: tuple = ()
