"""
--- yaml
title: workflow_instance
file_name: workflow_instance.py
file_location: ~/anomalon/anomalon_kernel/domain/workflow/aggregates/
status: Mature
invariance_level: Tier 3
logic_system: Category Theory / DDD
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from datetime import datetime, timezone
from uuid import UUID, uuid4

from ..events import (
    AgentSpawned,
    AgentWorkAssigned,
    DomainEvent,
    EvalSubmitted,
    StateTransitioned,
    UOWCompleted,
    UOWCreated,
    WorkflowCompleted,
    WorkflowCreated,
    WorkflowFailed,
    WorkflowStarted,
)
from ..value_objects import (
    EvalPhase,
    SprintNumber,
    UOWStatus,
    WorkflowState,
    WorkItem,
)


class InvalidStateTransition(Exception):
    """Raised when attempting invalid state transition."""

    def __init__(self, from_state: WorkflowState, to_state: WorkflowState) -> None:
        self.from_state = from_state
        self.to_state = to_state
        super().__init__(f"Cannot transition from {from_state.value} to {to_state.value}")

class WorkflowInvariantViolation(Exception):
    """Raised when a workflow invariant is violated."""

SPRINT_WORKFLOW_TRANSITIONS: dict[WorkflowState, set[WorkflowState]] = {
    WorkflowState.PENDING: {WorkflowState.INITIALIZING, WorkflowState.CANCELLED},
    WorkflowState.INITIALIZING: {WorkflowState.ORCHESTRATOR_ACTIVATING, WorkflowState.FAILED},
    WorkflowState.ORCHESTRATOR_ACTIVATING: {WorkflowState.MANAGER_ACTIVATING, WorkflowState.FAILED},
    WorkflowState.MANAGER_ACTIVATING: {WorkflowState.UOW_CREATING, WorkflowState.FAILED},
    WorkflowState.UOW_CREATING: {WorkflowState.WORK_DISTRIBUTING, WorkflowState.FAILED},
    WorkflowState.WORK_DISTRIBUTING: {WorkflowState.WORK_EXECUTING, WorkflowState.FAILED},
    WorkflowState.WORK_EXECUTING: {WorkflowState.EVALS_COLLECTING, WorkflowState.FAILED},
    WorkflowState.EVALS_COLLECTING: {WorkflowState.FINALIZING, WorkflowState.FAILED},
    WorkflowState.FINALIZING: {WorkflowState.COMPLETED, WorkflowState.FAILED},
    WorkflowState.COMPLETED: set(),
    WorkflowState.FAILED: set(),
    WorkflowState.CANCELLED: set(),
}

@dataclass(frozen=True)
class UnitOfWork:
    """Immutable unit of work within a workflow."""

    uow_id: UUID
    objective_key: str
    objective_description: str
    work_items: tuple

    assigned_agent_id: UUID | None = None
    assigned_agent_role: str | None = None
    status: UOWStatus = UOWStatus.PENDING
    started_at: datetime | None = None
    completed_at: datetime | None = None
    activation_eval_id: UUID | None = None
    deactivation_eval_id: UUID | None = None

    @property
    def items_completed(self) -> int:
        return len(self.work_items) if self.status == UOWStatus.COMPLETED else 0

    def with_assignment(self, agent_id: UUID, agent_role: str) -> "UnitOfWork":
        if self.status != UOWStatus.PENDING:
            raise WorkflowInvariantViolation(f"Cannot assign UOW in status {self.status.value}")
        return replace(
            self,
            assigned_agent_id=agent_id,
            assigned_agent_role=agent_role,
            status=UOWStatus.ASSIGNED,
        )

    def with_started(self) -> "UnitOfWork":
        if self.status != UOWStatus.ASSIGNED:
            raise WorkflowInvariantViolation(f"Cannot start UOW in status {self.status.value}")
        return replace(
            self,
            status=UOWStatus.IN_PROGRESS,
            started_at=datetime.now(timezone.utc),
        )

    def with_completed(self) -> "UnitOfWork":
        if self.status != UOWStatus.IN_PROGRESS:
            raise WorkflowInvariantViolation(f"Cannot complete UOW in status {self.status.value}")
        return replace(
            self,
            status=UOWStatus.COMPLETED,
            completed_at=datetime.now(timezone.utc),
        )

    def with_blocked(self, reason: str | None = None) -> "UnitOfWork":
        return replace(self, status=UOWStatus.BLOCKED)

    def with_failed(self, reason: str | None = None) -> "UnitOfWork":
        return replace(self, status=UOWStatus.FAILED)

    def with_activation_eval(self, eval_id: UUID) -> "UnitOfWork":
        return replace(self, activation_eval_id=eval_id)

    def with_deactivation_eval(self, eval_id: UUID) -> "UnitOfWork":
        return replace(self, deactivation_eval_id=eval_id)

@dataclass(frozen=True)
class EvalSubmission:
    """Immutable evaluation submission record."""

    submission_id: UUID
    agent_id: UUID
    eval_phase: EvalPhase
    template_id: UUID
    eval_json: tuple
    is_valid: bool | None = None
    validation_errors: tuple | None = None
    written_at: datetime | None = None
    target_eval_id: UUID | None = None

    @classmethod
    def create(
        cls,
        agent_id: UUID,
        eval_phase: EvalPhase,
        template_id: UUID,
        eval_json: dict,
    ) -> "EvalSubmission":
        return cls(
            submission_id=uuid4(),
            agent_id=agent_id,
            eval_phase=eval_phase,
            template_id=template_id,
            eval_json=tuple(eval_json.items()),
        )

    def get_eval_dict(self) -> dict:
        return dict(self.eval_json)

    def with_validation(self, is_valid: bool, errors: dict | None = None) -> "EvalSubmission":
        return replace(
            self,
            is_valid=is_valid,
            validation_errors=tuple(errors.items()) if errors else None,
        )

    def with_written(self, written_at: datetime, target_eval_id: UUID) -> "EvalSubmission":
        return replace(
            self,
            written_at=written_at,
            target_eval_id=target_eval_id,
        )

@dataclass
class WorkflowInstance:
    """Aggregate root for workflow execution."""

    instance_id: UUID
    wf_id: UUID | None
    wf_typ_id: UUID
    wf_type_name: str
    sprint: SprintNumber
    state: WorkflowState = WorkflowState.PENDING
    state_entered_at: datetime = field(default_factory=lambda: datetime.now(timezone.utc))
    previous_state: WorkflowState | None = None
    orchestrator_agent_id: UUID | None = None
    manager_agent_id: UUID | None = None
    correlation_id: UUID = field(default_factory=uuid4)
    created_at: datetime = field(default_factory=lambda: datetime.now(timezone.utc))
    started_at: datetime | None = None
    completed_at: datetime | None = None
    units_of_work: list[UnitOfWork] = field(default_factory=list)
    spawned_agents: list[UUID] = field(default_factory=list)
    eval_submissions: list[EvalSubmission] = field(default_factory=list)
    error_count: int = 0
    last_error: dict | None = None
    _events: list[DomainEvent] = field(default_factory=list, repr=False)

    @classmethod
    def create(
        cls,
        wf_id: UUID | None,
        wf_typ_id: UUID,
        wf_type_name: str,
        sprint_number: str,
        orchestrator_id: UUID | None = None,
    ) -> "WorkflowInstance":
        instance = cls(
            instance_id=uuid4(),
            wf_id=wf_id,
            wf_typ_id=wf_typ_id,
            wf_type_name=wf_type_name,
            sprint=SprintNumber(sprint_number),
            orchestrator_agent_id=orchestrator_id,
        )
        instance._events.append(
            WorkflowCreated(
                instance_id=instance.instance_id,
                wf_type=wf_type_name,
                sprint_number=sprint_number,
                orchestrator_id=orchestrator_id,
            )
        )
        return instance

    def can_transition_to(self, new_state: WorkflowState) -> bool:
        allowed = SPRINT_WORKFLOW_TRANSITIONS.get(self.state, set())
        return new_state in allowed

    def transition_to(self, new_state: WorkflowState, reason: str | None = None) -> None:
        if not self.can_transition_to(new_state):
            raise InvalidStateTransition(self.state, new_state)
        old_state = self.state
        self.previous_state = old_state  # type: ignore[misc]
        self.state = new_state  # type: ignore[misc]
        self.state_entered_at = datetime.now(timezone.utc)  # type: ignore[misc]
        if new_state == WorkflowState.INITIALIZING and self.started_at is None:
            self.started_at = datetime.now(timezone.utc)  # type: ignore[misc]
        elif new_state.is_terminal():
            self.completed_at = datetime.now(timezone.utc)  # type: ignore[misc]
        self._events.append(
            StateTransitioned(
                instance_id=self.instance_id,
                from_state=old_state,
                to_state=new_state,
                reason=reason,
            )
        )

    def start(self, orchestrator_id: UUID) -> None:
        if self.state != WorkflowState.PENDING:
            raise WorkflowInvariantViolation("Can only start a pending workflow")
        self.orchestrator_agent_id = orchestrator_id  # type: ignore[misc]
        self.transition_to(WorkflowState.INITIALIZING, "Workflow started")
        self._events.append(WorkflowStarted(instance_id=self.instance_id, orchestrator_id=orchestrator_id))

    def set_manager(self, manager_id: UUID) -> None:
        if self.state not in (WorkflowState.ORCHESTRATOR_ACTIVATING, WorkflowState.MANAGER_ACTIVATING):
            raise WorkflowInvariantViolation(f"Cannot set manager in state {self.state}")
        self.manager_agent_id = manager_id  # type: ignore[misc]

    def spawn_agent(self, agent_id: UUID, agent_name: str, role: str, spawn_request_id: UUID) -> None:
        if agent_id not in self.spawned_agents:
            self.spawned_agents.append(agent_id)
        self._events.append(
            AgentSpawned(
                instance_id=self.instance_id,
                agent_id=agent_id,
                agent_name=agent_name,
                agent_role=role,
                spawn_request_id=spawn_request_id,
            )
        )

    def create_uow(
        self,
        objective_key: str,
        objective_description: str,
        work_items: list[WorkItem],
    ) -> UnitOfWork:
        if self.state not in (WorkflowState.UOW_CREATING, WorkflowState.WORK_DISTRIBUTING):
            raise WorkflowInvariantViolation(f"Cannot create UOW in state {self.state}")
        if any(uow.objective_key == objective_key for uow in self.units_of_work):
            raise WorkflowInvariantViolation(f"Duplicate objective key: {objective_key}")
        uow = UnitOfWork(
            uow_id=uuid4(),
            objective_key=objective_key,
            objective_description=objective_description,
            work_items=tuple(work_items),
        )
        self.units_of_work.append(uow)
        self._events.append(
            UOWCreated(
                instance_id=self.instance_id,
                uow_id=uow.uow_id,
                objective_key=objective_key,
                work_item_count=len(work_items),
            )
        )
        return uow

    def assign_work(self, uow_id: UUID, agent_id: UUID, agent_role: str) -> None:
        uow = self._get_uow(uow_id)
        updated_uow = uow.with_assignment(agent_id, agent_role)
        self._replace_uow(uow_id, updated_uow)
        self._events.append(
            AgentWorkAssigned(
                instance_id=self.instance_id,
                agent_id=agent_id,
                uow_id=uow_id,
                work_item_count=len(updated_uow.work_items),
            )
        )

    def start_uow(self, uow_id: UUID) -> None:
        uow = self._get_uow(uow_id)
        self._replace_uow(uow_id, uow.with_started())

    def complete_uow(self, uow_id: UUID) -> None:
        uow = self._get_uow(uow_id)
        updated_uow = uow.with_completed()
        self._replace_uow(uow_id, updated_uow)
        self._events.append(
            UOWCompleted(
                instance_id=self.instance_id,
                uow_id=uow_id,
                agent_id=updated_uow.assigned_agent_id,
                items_completed=updated_uow.items_completed,
            )
        )

    def _get_uow(self, uow_id: UUID) -> UnitOfWork:
        for uow in self.units_of_work:
            if uow.uow_id == uow_id:
                return uow
        raise WorkflowInvariantViolation(f"UOW not found: {uow_id}")

    def _replace_uow(self, uow_id: UUID, new_uow: UnitOfWork) -> None:
        for i, uow in enumerate(self.units_of_work):
            if uow.uow_id == uow_id:
                self.units_of_work[i] = new_uow
                return
        raise WorkflowInvariantViolation(f"UOW not found for replacement: {uow_id}")

    @property
    def all_work_complete(self) -> bool:
        return all(uow.status == UOWStatus.COMPLETED for uow in self.units_of_work)

    @property
    def pending_uow_count(self) -> int:
        return sum(1 for uow in self.units_of_work if uow.status == UOWStatus.PENDING)

    def submit_eval(
        self,
        agent_id: UUID,
        eval_phase: EvalPhase,
        template_id: UUID,
        eval_json: dict,
    ) -> EvalSubmission:
        for sub in self.eval_submissions:
            if sub.agent_id == agent_id and sub.eval_phase == eval_phase:
                raise WorkflowInvariantViolation(f"Duplicate eval submission: {agent_id} / {eval_phase.value}")
        submission = EvalSubmission.create(
            agent_id=agent_id,
            eval_phase=eval_phase,
            template_id=template_id,
            eval_json=eval_json,
        )
        self.eval_submissions.append(submission)
        self._events.append(
            EvalSubmitted(
                instance_id=self.instance_id,
                submission_id=submission.submission_id,
                agent_id=agent_id,
                eval_phase=eval_phase,
                template_id=template_id,
            )
        )
        return submission

    def mark_eval_written(
        self,
        submission_id: UUID,
        written_at: datetime,
        target_eval_id: UUID,
    ) -> None:
        for i, sub in enumerate(self.eval_submissions):
            if sub.submission_id == submission_id:
                self.eval_submissions[i] = sub.with_written(written_at, target_eval_id)
                return
        raise WorkflowInvariantViolation(f"Eval submission not found: {submission_id}")

    def get_pending_evals(self, phase: EvalPhase | None = None) -> list[EvalSubmission]:
        return [
            sub
            for sub in self.eval_submissions
            if sub.written_at is None and (phase is None or sub.eval_phase == phase)
        ]

    @property
    def all_activation_evals_collected(self) -> bool:
        submitted = {sub.agent_id for sub in self.eval_submissions if sub.eval_phase == EvalPhase.ACTIVATION}
        return set(self.spawned_agents).issubset(submitted)

    @property
    def all_deactivation_evals_collected(self) -> bool:
        submitted = {sub.agent_id for sub in self.eval_submissions if sub.eval_phase == EvalPhase.DEACTIVATION}
        return set(self.spawned_agents).issubset(submitted)

    def complete(self) -> None:
        self.transition_to(WorkflowState.COMPLETED, "Workflow completed successfully")
        duration = (self.completed_at - self.started_at).total_seconds() if self.completed_at and self.started_at else 0
        self._events.append(
            WorkflowCompleted(
                instance_id=self.instance_id,
                duration_seconds=duration,
                agents_used=len(self.spawned_agents),
                evals_collected=len(self.eval_submissions),
            )
        )

    def fail(self, error_code: str, error_message: str) -> None:
        old_state = self.state
        self.transition_to(WorkflowState.FAILED, error_message)
        self.error_count += 1  # type: ignore[misc]
        self.last_error = {  # type: ignore[misc]
            "code": error_code,
            "message": error_message,
            "state": old_state.value,
            "occurred_at": datetime.now(timezone.utc).isoformat(),
        }
        self._events.append(
            WorkflowFailed(
                instance_id=self.instance_id,
                error_code=error_code,
                error_message=error_message,
                failed_at_state=old_state,
            )
        )

    def collect_events(self) -> list[DomainEvent]:
        events = self._events.copy()
        self._events.clear()
        return events

    def has_pending_events(self) -> bool:
        return len(self._events) > 0
