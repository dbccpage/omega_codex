"""
--- yaml
title: lifecycle
file_name: lifecycle.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Lifecycle Handlers

Handlers for workflow lifecycle commands:
- InitializeWorkflow: Initialize a new workflow instance
- TransitionState: Transition workflow to a new state
- FinalizeWorkflow: Finalize and complete workflow

These handlers manage the workflow state machine:
PENDING -> INITIALIZING -> ORCHESTRATOR_ACTIVATING -> ... -> COMPLETED

STORY-024-003: Added CancelledError handling.
"""

import asyncio
from datetime import datetime, timezone
from typing import Optional, Type

import structlog

from ..commands.definitions import (
    FinalizeWorkflowCommand,
    InitializeWorkflowCommand,
    TransitionStateCommand,
)
from ..domain.aggregates.workflow_instance import InvalidStateTransition, WorkflowInstance
from ..domain.value_objects import WorkflowState
from .primitives import CommandHandler, CommandResult

logger = structlog.get_logger()


class InitializeWorkflowHandler(CommandHandler[InitializeWorkflowCommand]):
    """
    Handler for InitializeWorkflowCommand.

    Initializes a workflow from PENDING state, setting up:
    - Started timestamp
    - Transition to INITIALIZING state
    - Preparation for orchestrator activation
    """

    @property
    def command_type(self) -> Type[InitializeWorkflowCommand]:
        return InitializeWorkflowCommand

    async def validate(self, command: InitializeWorkflowCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate the workflow can be initialized."""
        if workflow.state != WorkflowState.PENDING:
            return f"Workflow must be in PENDING state, currently in {workflow.state.value}"

        if not command.wf_type_name:
            return "wf_type_name is required"

        if not command.sprint_number:
            return "sprint_number is required"

        return None

    async def handle(self, command: InitializeWorkflowCommand, workflow: WorkflowInstance) -> CommandResult:
        """Initialize the workflow."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            wf_type=command.wf_type_name,
            sprint=command.sprint_number,
        )

        try:
            # Transition to INITIALIZING
            workflow.transition_to(
                WorkflowState.INITIALIZING,
                reason=f"Initialized for sprint {command.sprint_number}",
            )

            log.info(
                "workflow_initialized",
                new_state=workflow.state.value,
            )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "state": workflow.state.value,
                    "sprint_number": str(workflow.sprint),
                    "wf_type": workflow.wf_type_name,
                },
            )

        except InvalidStateTransition as e:
            log.warning("initialization_failed", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="InitializeWorkflowHandler")
            raise

        except Exception as e:
            log.exception("initialization_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="INITIALIZATION_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class TransitionStateHandler(CommandHandler[TransitionStateCommand]):
    """
    Handler for TransitionStateCommand.

    Transitions workflow between states following the state machine:
    PENDING -> INITIALIZING -> ORCHESTRATOR_ACTIVATING -> MANAGER_ACTIVATING
    -> UOW_CREATING -> WORK_DISTRIBUTING -> WORK_EXECUTING
    -> EVALS_COLLECTING -> FINALIZING -> COMPLETED

    Also handles transitions to terminal states (FAILED, CANCELLED).
    """

    @property
    def command_type(self) -> Type[TransitionStateCommand]:
        return TransitionStateCommand

    async def validate(self, command: TransitionStateCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate the state transition is allowed."""
        if not command.target_state:
            return "target_state is required"

        # Parse target state
        try:
            target = WorkflowState(command.target_state)
        except ValueError:
            valid_states = [s.value for s in WorkflowState]
            return f"Invalid target_state '{command.target_state}'. Valid states: {valid_states}"

        # Check if transition is valid
        if not workflow.can_transition_to(target):
            allowed = [s.value for s in WorkflowState if workflow.can_transition_to(s)]
            return f"Cannot transition from {workflow.state.value} to {target.value}. Allowed: {allowed}"

        return None

    async def handle(self, command: TransitionStateCommand, workflow: WorkflowInstance) -> CommandResult:
        """Perform the state transition."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            current_state=workflow.state.value,
            target_state=command.target_state,
        )

        try:
            target = WorkflowState(command.target_state)
            previous_state = workflow.state

            workflow.transition_to(target, reason=command.reason)

            log.info(
                "state_transitioned",
                from_state=previous_state.value,
                to_state=workflow.state.value,
            )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "previous_state": previous_state.value,
                    "current_state": workflow.state.value,
                    "reason": command.reason,
                    "is_terminal": workflow.state.is_terminal(),
                },
            )

        except InvalidStateTransition as e:
            log.warning("transition_rejected", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="TransitionStateHandler")
            raise

        except Exception as e:
            log.exception("transition_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="TRANSITION_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class FinalizeWorkflowHandler(CommandHandler[FinalizeWorkflowCommand]):
    """
    Handler for FinalizeWorkflowCommand.

    Finalizes a workflow, marking it as COMPLETED:
    - Validates all work is complete
    - Validates all evaluations are collected
    - Transitions to COMPLETED state
    - Generates completion metrics
    """

    @property
    def command_type(self) -> Type[FinalizeWorkflowCommand]:
        return FinalizeWorkflowCommand

    async def validate(self, command: FinalizeWorkflowCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate the workflow can be finalized."""
        # Must be in FINALIZING state
        if workflow.state != WorkflowState.FINALIZING:
            return f"Workflow must be in FINALIZING state, currently in {workflow.state.value}"

        # Check all work is complete
        if not workflow.all_work_complete and workflow.units_of_work:
            pending = workflow.pending_uow_count
            return f"Cannot finalize: {pending} units of work still pending"

        return None

    async def handle(self, command: FinalizeWorkflowCommand, workflow: WorkflowInstance) -> CommandResult:
        """Finalize the workflow."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            agents_used=len(workflow.spawned_agents),
            uow_count=len(workflow.units_of_work),
            evals_count=len(workflow.eval_submissions),
        )

        try:
            # Transition to COMPLETED
            workflow.complete()

            # Calculate duration
            duration_seconds = 0.0
            if workflow.started_at and workflow.completed_at:
                duration_seconds = (workflow.completed_at - workflow.started_at).total_seconds()

            log.info(
                "workflow_finalized",
                duration_seconds=duration_seconds,
            )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "state": workflow.state.value,
                    "duration_seconds": duration_seconds,
                    "agents_used": len(workflow.spawned_agents),
                    "units_of_work_completed": len(workflow.units_of_work),
                    "evaluations_collected": len(workflow.eval_submissions),
                    "error_count": workflow.error_count,
                },
            )

        except InvalidStateTransition as e:
            log.warning("finalization_rejected", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="FinalizeWorkflowHandler")
            raise

        except Exception as e:
            log.exception("finalization_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="FINALIZATION_ERROR",
                error_message=str(e),
                should_retry=True,
            )
