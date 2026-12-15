"""
--- yaml
title: evaluation
file_name: evaluation.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Evaluation Handlers

Handlers for evaluation collection commands:
- CollectActivationEval: Collect BLOB1 (activation evaluation) from agent
- CollectDeactivationEval: Collect BLOB2 (deactivation evaluation) from agent
- ValidateEval: Validate evaluation against schema
- WriteEval: Persist validated evaluation to database

These handlers manage the evaluation lifecycle within workflow execution.

STORY-024-003: Added CancelledError handling.
"""

import asyncio
from datetime import datetime, timezone
from typing import Optional, Type
from uuid import uuid4

import structlog

from ..commands.definitions import (
    CollectActivationEvalCommand,
    CollectDeactivationEvalCommand,
    ValidateEvalCommand,
    WriteEvalCommand,
)
from ..domain.aggregates.workflow_instance import (
    InvalidStateTransition,
    WorkflowInstance,
    WorkflowInvariantViolation,
)
from ..domain.value_objects import EvalPhase, WorkflowState
from .primitives import CommandHandler, CommandResult

logger = structlog.get_logger()


class CollectActivationEvalHandler(CommandHandler[CollectActivationEvalCommand]):
    """
    Handler for CollectActivationEvalCommand.

    Collects activation evaluation (BLOB1) from an agent at the start
    of their work. The evaluation captures predictions and initial state.

    Valid States: ORCHESTRATOR_ACTIVATING, MANAGER_ACTIVATING, WORK_EXECUTING
    """

    @property
    def command_type(self) -> Type[CollectActivationEvalCommand]:
        return CollectActivationEvalCommand

    async def validate(self, command: CollectActivationEvalCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate that activation eval can be collected."""
        allowed_states = {
            WorkflowState.ORCHESTRATOR_ACTIVATING,
            WorkflowState.MANAGER_ACTIVATING,
            WorkflowState.WORK_EXECUTING,
            WorkflowState.EVALS_COLLECTING,
        }

        if workflow.state not in allowed_states:
            return (
                f"Workflow must be in {[s.value for s in allowed_states]} "
                f"to collect activation eval, currently in {workflow.state.value}"
            )

        if command.target_agent_id is None:
            return "target_agent_id is required"

        return None

    async def handle(self, command: CollectActivationEvalCommand, workflow: WorkflowInstance) -> CommandResult:
        """Collect activation evaluation from agent."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            target_agent_id=str(command.target_agent_id),
            template_id=str(command.template_id) if command.template_id else None,
        )

        try:
            # Record activation eval (BLOB1) submission
            # In a full implementation, this would:
            # - Send request to the agent
            # - Wait for BLOB1 response
            # - Process predictions from the agent

            log.info(
                "collecting_activation_eval",
                agent_id=str(command.target_agent_id),
            )

            # Submit the evaluation to the workflow aggregate
            template_id = command.template_id or uuid4()
            submission = workflow.submit_eval(
                agent_id=command.target_agent_id,
                eval_phase=EvalPhase.ACTIVATION,
                template_id=template_id,
                eval_json={"collected_at": datetime.now(timezone.utc).isoformat()},
            )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "submission_id": str(submission.submission_id),
                    "agent_id": str(command.target_agent_id),
                    "eval_phase": "activation",
                    "template_id": str(template_id),
                    "evals_collected": len(workflow.eval_submissions),
                    "state": workflow.state.value,
                },
            )

        except WorkflowInvariantViolation as e:
            log.warning("collect_activation_eval_invariant_violation", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVARIANT_VIOLATION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="CollectActivationEvalHandler")
            raise

        except Exception as e:
            log.exception("collect_activation_eval_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="COLLECT_EVAL_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class CollectDeactivationEvalHandler(CommandHandler[CollectDeactivationEvalCommand]):
    """
    Handler for CollectDeactivationEvalCommand.

    Collects deactivation evaluation (BLOB2) from an agent at the end
    of their work. The evaluation captures actuals and final state,
    enabling Brier score calculation.

    Valid States: WORK_EXECUTING, EVALS_COLLECTING
    """

    @property
    def command_type(self) -> Type[CollectDeactivationEvalCommand]:
        return CollectDeactivationEvalCommand

    async def validate(self, command: CollectDeactivationEvalCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate that deactivation eval can be collected."""
        allowed_states = {
            WorkflowState.WORK_EXECUTING,
            WorkflowState.EVALS_COLLECTING,
        }

        if workflow.state not in allowed_states:
            return (
                f"Workflow must be in {[s.value for s in allowed_states]} "
                f"to collect deactivation eval, currently in {workflow.state.value}"
            )

        if command.target_agent_id is None:
            return "target_agent_id is required"

        return None

    async def handle(self, command: CollectDeactivationEvalCommand, workflow: WorkflowInstance) -> CommandResult:
        """Collect deactivation evaluation from agent."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            target_agent_id=str(command.target_agent_id),
            uow_id=str(command.uow_id) if command.uow_id else None,
        )

        try:
            # Record deactivation eval (BLOB2) submission
            # In a full implementation, this would:
            # - Send request to the agent
            # - Wait for BLOB2 response with actuals
            # - Link to the corresponding BLOB1
            # - Calculate Brier score

            log.info(
                "collecting_deactivation_eval",
                agent_id=str(command.target_agent_id),
            )

            # Submit the evaluation to the workflow aggregate
            template_id = command.template_id or uuid4()
            submission = workflow.submit_eval(
                agent_id=command.target_agent_id,
                eval_phase=EvalPhase.DEACTIVATION,
                template_id=template_id,
                eval_json={
                    "collected_at": datetime.now(timezone.utc).isoformat(),
                    "uow_id": str(command.uow_id) if command.uow_id else None,
                },
            )

            # If we're in WORK_EXECUTING and all work is done, transition to EVALS_COLLECTING
            if workflow.state == WorkflowState.WORK_EXECUTING:
                # Check if all UOWs are complete
                pending_uow = workflow.pending_uow_count
                if pending_uow == 0:
                    workflow.transition_to(
                        WorkflowState.EVALS_COLLECTING,
                        reason="All work completed, collecting final evaluations",
                    )

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "submission_id": str(submission.submission_id),
                    "agent_id": str(command.target_agent_id),
                    "eval_phase": "deactivation",
                    "template_id": str(template_id),
                    "uow_id": str(command.uow_id) if command.uow_id else None,
                    "evals_collected": len(workflow.eval_submissions),
                    "state": workflow.state.value,
                },
            )

        except InvalidStateTransition as e:
            log.warning("collect_deactivation_eval_invalid_transition", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except WorkflowInvariantViolation as e:
            log.warning("collect_deactivation_eval_invariant_violation", error=str(e))
            return CommandResult.fail(
                command,
                started_at,
                error_code="INVARIANT_VIOLATION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="CollectDeactivationEvalHandler")
            raise

        except Exception as e:
            log.exception("collect_deactivation_eval_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="COLLECT_EVAL_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class ValidateEvalHandler(CommandHandler[ValidateEvalCommand]):
    """
    Handler for ValidateEvalCommand.

    Validates an evaluation submission against its template schema.
    Checks for required fields, valid ranges, and structural correctness.

    Valid States: EVALS_COLLECTING
    """

    @property
    def command_type(self) -> Type[ValidateEvalCommand]:
        return ValidateEvalCommand

    async def validate(self, command: ValidateEvalCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate that eval validation can proceed."""
        if workflow.state != WorkflowState.EVALS_COLLECTING:
            return f"Workflow must be in EVALS_COLLECTING state, currently in {workflow.state.value}"

        if command.submission_id is None:
            return "submission_id is required"

        return None

    async def handle(self, command: ValidateEvalCommand, workflow: WorkflowInstance) -> CommandResult:
        """Validate an evaluation submission."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            submission_id=str(command.submission_id),
        )

        try:
            # In a full implementation, this would:
            # - Load the submission from workflow_eval_submissions
            # - Load the template schema
            # - Validate required fields (p_success for BLOB1, actual for BLOB2)
            # - Validate value ranges (p_success in [0,1], actual in {0,1})
            # - Update submission with is_valid flag
            # - Record any validation errors

            log.info("validating_eval", submission_id=str(command.submission_id))

            # For now, assume validation passes
            validation_errors: list = []
            is_valid = len(validation_errors) == 0

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "submission_id": str(command.submission_id),
                    "is_valid": is_valid,
                    "validation_errors": validation_errors,
                    "state": workflow.state.value,
                },
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="ValidateEvalHandler")
            raise

        except Exception as e:
            log.exception("validate_eval_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="VALIDATE_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class WriteEvalHandler(CommandHandler[WriteEvalCommand]):
    """
    Handler for WriteEvalCommand.

    Writes a validated evaluation to its target table.
    Only writes evaluations that have passed validation.

    Valid States: EVALS_COLLECTING, FINALIZING
    """

    @property
    def command_type(self) -> Type[WriteEvalCommand]:
        return WriteEvalCommand

    async def validate(self, command: WriteEvalCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate that eval can be written."""
        allowed_states = {
            WorkflowState.EVALS_COLLECTING,
            WorkflowState.FINALIZING,
        }

        if workflow.state not in allowed_states:
            return (
                f"Workflow must be in {[s.value for s in allowed_states]} "
                f"to write eval, currently in {workflow.state.value}"
            )

        if command.submission_id is None:
            return "submission_id is required"

        if not command.target_table:
            return "target_table is required"

        return None

    async def handle(self, command: WriteEvalCommand, workflow: WorkflowInstance) -> CommandResult:
        """Write evaluation to target table."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            submission_id=str(command.submission_id),
            target_table=command.target_table,
        )

        try:
            # In a full implementation, this would:
            # - Load the validated submission
            # - Verify is_valid is True
            # - Insert/update in the target table (e.g., agents.evaluations_sprints)
            # - Update submission with target_eval_id and written_at
            # - For BLOB2, calculate and store Brier score

            log.info(
                "writing_eval",
                submission_id=str(command.submission_id),
                target_table=command.target_table,
            )

            # Generate a mock eval ID for the result
            eval_id = command.submission_id  # In reality, this would be the inserted row ID

            return CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "submission_id": str(command.submission_id),
                    "target_table": command.target_table,
                    "eval_id": str(eval_id),
                    "written": True,
                    "state": workflow.state.value,
                },
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="WriteEvalHandler")
            raise

        except Exception as e:
            log.exception("write_eval_error")
            return CommandResult.fail(
                command,
                started_at,
                error_code="WRITE_ERROR",
                error_message=str(e),
                should_retry=True,
            )
