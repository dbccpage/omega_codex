"""
--- yaml
title: workflow_instance
file_name: workflow_instance.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/domain/aggregates/
status: Goo
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
WorkflowInstance Aggregate Root

The central aggregate for workflow orchestration.
Encapsulates all workflow state and business rules.
"""

from dataclasses import dataclass, field, replace
from datetime import datetime, timezone
from typing import Dict, List, Optional, Set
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

    def __init__(self, from_state: WorkflowState, to_state: WorkflowState):
        self.from_state = from_state
        self.to_state = to_state
        super().__init__(f"Cannot transition from {from_state.value} to {to_state.value}")


class WorkflowInvariantViolation(Exception):
    """Raised when a workflow invariant is violated."""


# Valid state transitions per workflow type
SPRINT_WORKFLOW_TRANSITIONS: Dict[WorkflowState, Set[WorkflowState]] = {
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
    """Immutable entity representing a unit of work within a workflow.

    State changes return new instances. The aggregate root manages
    the collection and replaces instances as needed.

    Sprint 021: STORY-021-004 - Changed status from str to UOWStatus enum.
    """

    uow_id: UUID
    objective_key: str
    objective_description: str
    work_items: tuple  # Immutable tuple instead of list

    assigned_agent_id: Optional[UUID] = None
    assigned_agent_role: Optional[str] = None

    status: UOWStatus = UOWStatus.PENDING
    started_at: Optional[datetime] = None
    completed_at: Optional[datetime] = None

    activation_eval_id: Optional[UUID] = None
    deactivation_eval_id: Optional[UUID] = None

    @property
    def items_completed(self) -> int:
        # In a real impl, track per-item completion
        return len(self.work_items) if self.status == UOWStatus.COMPLETED else 0

    def with_assignment(self, agent_id: UUID, agent_role: str) -> "UnitOfWork":
        """Return new UnitOfWork with agent assignment."""
        if self.status != UOWStatus.PENDING:
            raise WorkflowInvariantViolation(f"Cannot assign UOW in status {self.status.value}")
        return replace(
            self,
            assigned_agent_id=agent_id,
            assigned_agent_role=agent_role,
            status=UOWStatus.ASSIGNED,
        )

    def with_started(self) -> "UnitOfWork":
        """Return new UnitOfWork in started state."""
        if self.status != UOWStatus.ASSIGNED:
            raise WorkflowInvariantViolation(f"Cannot start UOW in status {self.status.value}")
        return replace(
            self,
            status=UOWStatus.IN_PROGRESS,
            started_at=datetime.now(timezone.utc),
        )

    def with_completed(self) -> "UnitOfWork":
        """Return new UnitOfWork in completed state."""
        if self.status != UOWStatus.IN_PROGRESS:
            raise WorkflowInvariantViolation(f"Cannot complete UOW in status {self.status.value}")
        return replace(
            self,
            status=UOWStatus.COMPLETED,
            completed_at=datetime.now(timezone.utc),
        )

    def with_blocked(self, reason: Optional[str] = None) -> "UnitOfWork":
        """Return new UnitOfWork in blocked state."""
        return replace(self, status=UOWStatus.BLOCKED)

    def with_failed(self, reason: Optional[str] = None) -> "UnitOfWork":
        """Return new UnitOfWork in failed state."""
        return replace(self, status=UOWStatus.FAILED)

    def with_activation_eval(self, eval_id: UUID) -> "UnitOfWork":
        """Return new UnitOfWork with activation eval ID."""
        return replace(self, activation_eval_id=eval_id)

    def with_deactivation_eval(self, eval_id: UUID) -> "UnitOfWork":
        """Return new UnitOfWork with deactivation eval ID."""
        return replace(self, deactivation_eval_id=eval_id)


@dataclass(frozen=True)
class EvalSubmission:
    """Immutable evaluation submission record.

    State changes return new instances. The aggregate root manages
    the collection and replaces instances as needed.
    """

    submission_id: UUID
    agent_id: UUID
    eval_phase: EvalPhase
    template_id: UUID
    eval_json: tuple  # Immutable - convert dict to tuple of items for hashing

    is_valid: Optional[bool] = None
    validation_errors: Optional[tuple] = None  # Immutable tuple of error items
    written_at: Optional[datetime] = None
    target_eval_id: Optional[UUID] = None

    @classmethod
    def create(
        cls,
        agent_id: UUID,
        eval_phase: EvalPhase,
        template_id: UUID,
        eval_json: dict,
    ) -> "EvalSubmission":
        """Factory to create EvalSubmission from dict."""
        return cls(
            submission_id=uuid4(),
            agent_id=agent_id,
            eval_phase=eval_phase,
            template_id=template_id,
            eval_json=tuple(eval_json.items()),
        )

    def get_eval_dict(self) -> dict:
        """Convert eval_json tuple back to dict."""
        return dict(self.eval_json)

    def with_validation(self, is_valid: bool, errors: Optional[dict] = None) -> "EvalSubmission":
        """Return new EvalSubmission with validation result."""
        return replace(
            self,
            is_valid=is_valid,
            validation_errors=tuple(errors.items()) if errors else None,
        )

    def with_written(self, written_at: datetime, target_eval_id: UUID) -> "EvalSubmission":
        """Return new EvalSubmission marked as written to database."""
        return replace(
            self,
            written_at=written_at,
            target_eval_id=target_eval_id,
        )


@dataclass
class WorkflowInstance:
    """
    Aggregate Root for workflow execution.

    Encapsulates:
    - Workflow state machine
    - Unit of work management
    - Agent spawn tracking
    - Evaluation collection
    - Domain event generation
    """

    instance_id: UUID
    wf_id: Optional[UUID]  # Deprecated - orchestration.workflows has no wf_id
    wf_typ_id: UUID  # Reference to workflows.workflow_types (orchestration)
    wf_type_name: str
    sprint: SprintNumber

    state: WorkflowState = WorkflowState.PENDING
    state_entered_at: datetime = field(default_factory=lambda: datetime.now(timezone.utc))
    previous_state: Optional[WorkflowState] = None

    orchestrator_agent_id: Optional[UUID] = None
    manager_agent_id: Optional[UUID] = None

    correlation_id: UUID = field(default_factory=uuid4)

    created_at: datetime = field(default_factory=lambda: datetime.now(timezone.utc))
    started_at: Optional[datetime] = None
    completed_at: Optional[datetime] = None

    # Collections
    units_of_work: List[UnitOfWork] = field(default_factory=list)
    spawned_agents: List[UUID] = field(default_factory=list)
    eval_submissions: List[EvalSubmission] = field(default_factory=list)

    # Metrics
    error_count: int = 0
    last_error: Optional[dict] = None

    # Domain events (collected, then persisted by repository)
    _events: List[DomainEvent] = field(default_factory=list, repr=False)

    # ================================================================
    # Factory Methods
    # ================================================================

    @classmethod
    def create(
        cls,
        wf_id: Optional[UUID],  # Deprecated - pass None, kept for compatibility
        wf_typ_id: UUID,
        wf_type_name: str,
        sprint_number: str,
        orchestrator_id: Optional[UUID] = None,
    ) -> "WorkflowInstance":
        """Factory method to create a new workflow instance."""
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

    # ================================================================
    # State Machine
    # ================================================================

    def can_transition_to(self, new_state: WorkflowState) -> bool:
        """Check if transition to new_state is valid."""
        allowed = SPRINT_WORKFLOW_TRANSITIONS.get(self.state, set())
        return new_state in allowed

    def transition_to(self, new_state: WorkflowState, reason: Optional[str] = None) -> None:
        """
        Transition to a new state.

        Raises:
            InvalidStateTransition: If transition is not allowed.
        """
        if not self.can_transition_to(new_state):
            raise InvalidStateTransition(self.state, new_state)

        old_state = self.state
        self.previous_state = old_state
        self.state = new_state
        self.state_entered_at = datetime.now(timezone.utc)

        # Update lifecycle timestamps
        if new_state == WorkflowState.INITIALIZING and self.started_at is None:
            self.started_at = datetime.now(timezone.utc)
        elif new_state.is_terminal():
            self.completed_at = datetime.now(timezone.utc)

        self._events.append(
            StateTransitioned(
                instance_id=self.instance_id,
                from_state=old_state,
                to_state=new_state,
                reason=reason,
            )
        )

    # ================================================================
    # Orchestration
    # ================================================================

    def start(self, orchestrator_id: UUID) -> None:
        """Start the workflow with an orchestrator."""
        if self.state != WorkflowState.PENDING:
            raise WorkflowInvariantViolation("Can only start a pending workflow")

        self.orchestrator_agent_id = orchestrator_id
        self.transition_to(WorkflowState.INITIALIZING, "Workflow started")

        self._events.append(
            WorkflowStarted(
                instance_id=self.instance_id,
                orchestrator_id=orchestrator_id,
            )
        )

    def set_manager(self, manager_id: UUID) -> None:
        """Set the manager agent (e.g., SADC_Director)."""
        if self.state not in (WorkflowState.ORCHESTRATOR_ACTIVATING, WorkflowState.MANAGER_ACTIVATING):
            raise WorkflowInvariantViolation(f"Cannot set manager in state {self.state}")

        self.manager_agent_id = manager_id

    def spawn_agent(self, agent_id: UUID, agent_name: str, role: str, spawn_request_id: UUID) -> None:
        """Record that an agent was spawned for this workflow."""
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

    # ================================================================
    # Unit of Work Management
    # ================================================================

    def create_uow(
        self,
        objective_key: str,
        objective_description: str,
        work_items: List[WorkItem],
    ) -> UnitOfWork:
        """Create a new unit of work."""
        if self.state not in (WorkflowState.UOW_CREATING, WorkflowState.WORK_DISTRIBUTING):
            raise WorkflowInvariantViolation(f"Cannot create UOW in state {self.state}")

        # Check for duplicate objective key
        if any(uow.objective_key == objective_key for uow in self.units_of_work):
            raise WorkflowInvariantViolation(f"Duplicate objective key: {objective_key}")

        uow = UnitOfWork(
            uow_id=uuid4(),
            objective_key=objective_key,
            objective_description=objective_description,
            work_items=tuple(work_items),  # Convert to immutable tuple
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
        """Assign a unit of work to an agent."""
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
        """Start a unit of work."""
        uow = self._get_uow(uow_id)
        updated_uow = uow.with_started()
        self._replace_uow(uow_id, updated_uow)

    def complete_uow(self, uow_id: UUID) -> None:
        """Mark a unit of work as completed."""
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
        """Get UOW by ID or raise."""
        for uow in self.units_of_work:
            if uow.uow_id == uow_id:
                return uow
        raise WorkflowInvariantViolation(f"UOW not found: {uow_id}")

    def _replace_uow(self, uow_id: UUID, new_uow: UnitOfWork) -> None:
        """Replace a UOW in the collection with a new instance."""
        for i, uow in enumerate(self.units_of_work):
            if uow.uow_id == uow_id:
                self.units_of_work[i] = new_uow
                return
        raise WorkflowInvariantViolation(f"UOW not found for replacement: {uow_id}")

    @property
    def all_work_complete(self) -> bool:
        """Check if all units of work are completed."""
        return all(uow.status == UOWStatus.COMPLETED for uow in self.units_of_work)

    @property
    def pending_uow_count(self) -> int:
        """Count of pending units of work."""
        return sum(1 for uow in self.units_of_work if uow.status == UOWStatus.PENDING)

    # ================================================================
    # Evaluation Management
    # ================================================================

    def submit_eval(
        self,
        agent_id: UUID,
        eval_phase: EvalPhase,
        template_id: UUID,
        eval_json: dict,
    ) -> EvalSubmission:
        """Submit an evaluation from an agent."""
        # Check for duplicate
        for sub in self.eval_submissions:
            if sub.agent_id == agent_id and sub.eval_phase == eval_phase:
                raise WorkflowInvariantViolation(f"Duplicate eval submission: {agent_id} / {eval_phase.value}")

        # Use factory method for immutable creation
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
        """Mark an eval submission as written to database."""
        for i, sub in enumerate(self.eval_submissions):
            if sub.submission_id == submission_id:
                self.eval_submissions[i] = sub.with_written(written_at, target_eval_id)
                return
        raise WorkflowInvariantViolation(f"Eval submission not found: {submission_id}")

    def get_pending_evals(self, phase: Optional[EvalPhase] = None) -> List[EvalSubmission]:
        """Get evaluations pending write to database."""
        return [
            sub
            for sub in self.eval_submissions
            if sub.written_at is None and (phase is None or sub.eval_phase == phase)
        ]

    @property
    def all_activation_evals_collected(self) -> bool:
        """Check if all spawned agents have submitted activation evals."""
        submitted = {sub.agent_id for sub in self.eval_submissions if sub.eval_phase == EvalPhase.ACTIVATION}
        return set(self.spawned_agents).issubset(submitted)

    @property
    def all_deactivation_evals_collected(self) -> bool:
        """Check if all spawned agents have submitted deactivation evals."""
        submitted = {sub.agent_id for sub in self.eval_submissions if sub.eval_phase == EvalPhase.DEACTIVATION}
        return set(self.spawned_agents).issubset(submitted)

    # ================================================================
    # Completion
    # ================================================================

    def complete(self) -> None:
        """Mark workflow as successfully completed."""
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
        """Mark workflow as failed."""
        old_state = self.state
        self.transition_to(WorkflowState.FAILED, error_message)
        self.error_count += 1
        self.last_error = {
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

    # ================================================================
    # Event Collection
    # ================================================================

    def collect_events(self) -> List[DomainEvent]:
        """Collect and clear pending domain events."""
        events = self._events.copy()
        self._events.clear()
        return events

    def has_pending_events(self) -> bool:
        """Check if there are pending events."""
        return len(self._events) > 0
