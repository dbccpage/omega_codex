"""
--- yaml
title: uow
file_name: uow.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Unit of Work Handlers

Handlers for UOW lifecycle commands:
- CreateUOW: Parse sprint documents and create units of work
- AssignWork: Assign a UOW to an agent
- ExecuteWorkItem: Execute a single work item

These handlers manage work distribution within workflow execution.

STORY-024-003: Added CancelledError handling.
STORY-122-0-002: Added branch discipline enforcement.
STORY-122-0-005: Added formal sprint docs enforcement.
"""

import asyncio
from datetime import datetime, timezone
from pathlib import Path
from typing import List, Optional, Type

import structlog

# Absolute import to avoid circular dependency
from anomalon_kernel.application.agents.workflow.handlers import primitives as base_handler

# STORY-122-0-002: Branch discipline enforcement
from anomalon_kernel.application.gates.sprint_gates import check_branch_match

from ...event_spine import get_event_spine
from ..commands.definitions import (
    AssignWorkCommand,
    CreateUOWCommand,
    ExecuteWorkItemCommand,
)
from ..domain.aggregates.workflow_instance import (
    InvalidStateTransition,
    WorkflowInstance,
    WorkflowInvariantViolation,
)
from ..domain.value_objects import CapabilitySet, ToolSet, UOWStatus, WorkflowState, WorkItem
from ..parsers.plan_parser import parse_plan_to_work_items, resolve_plan_path

logger = structlog.get_logger()

# Project root for finding sprint documents
PROJECT_ROOT = Path(__file__).parent.parent.parent.parent.parent


def _parse_sprint_docs(sprint_docs_path: str) -> List[WorkItem]:
    """
    Parse sprint plan to extract work items (one per story).

    Uses shared plan parser: resolves path to sprint_*_plan.md, parses
    ## Stories / ### STORY-XXX-NNN: Title (N pts) into WorkItem list.
    """
    resolved = resolve_plan_path(PROJECT_ROOT / sprint_docs_path)
    if resolved is None:
        logger.warning("sprint_docs_not_found", path=sprint_docs_path)
        return []
    raw = parse_plan_to_work_items(resolved)
    work_items = [
        WorkItem(
            item_id=wi["item_id"],
            title=wi["title"],
            description=wi.get("description", ""),
            required_skills=CapabilitySet.empty(),
            required_tools=ToolSet.empty(),
            suggested_role=wi.get("suggested_role"),
        )
        for wi in raw
    ]
    logger.info("sprint_docs_parsed", path=str(resolved), work_items_found=len(work_items))
    return work_items



class CreateUOWHandler(base_handler.CommandHandler[CreateUOWCommand]):
    """
    Handler for CreateUOWCommand.

    Creates a Unit of Work by parsing sprint documents and extracting
    work items (stories, tasks). Each UOW represents a cohesive set
    of work to be assigned to an agent.

    Valid States: UOW_CREATING, WORK_DISTRIBUTING
    Next State: WORK_DISTRIBUTING (after first UOW created)
    """

    @property
    def command_type(self) -> Type[CreateUOWCommand]:
        return CreateUOWCommand

    async def validate(self, command: CreateUOWCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate UOW can be created."""
        allowed_states = {WorkflowState.UOW_CREATING, WorkflowState.WORK_DISTRIBUTING}

        if workflow.state not in allowed_states:
            return (
                f"Workflow must be in {[s.value for s in allowed_states]} "
                f"to create UOW, currently in {workflow.state.value}"
            )

        # Either inline work_items (objective_key + work_items) or sprint_docs_path
        inline_items = getattr(command, "work_items", None)
        has_inline = bool(command.objective_key) and inline_items is not None and len(inline_items) > 0
        has_docs_path = bool(command.sprint_docs_path)

        if not has_inline and not has_docs_path:
            return "sprint_docs_path or (objective_key and work_items) is required"

        if has_docs_path:
            # STORY-122-0-002: Branch discipline enforcement
            sprint_id = str(workflow.sprint.value) if workflow.sprint else None
            if sprint_id:
                passed, reason = check_branch_match(sprint_id)
                if not passed:
                    return f"Branch discipline violation: {reason}"
            # STORY-122-0-005: Formal sprint docs enforcement
            sprint_dir = PROJECT_ROOT / command.sprint_docs_path

            # Dynamic import to avoid Sovereign Inversion violation (Kernel -> Backend)
            from importlib import import_module
            try:
                gates_module = import_module("backend.sdlc.development.gates")
                check_review_gates = gates_module.check_review_gates
                violations = check_review_gates(sprint_dir)
                if violations:
                    return f"Missing required sprint documents: {'; '.join(violations)}"
            except ImportError:
                logger.warning("sprint_gates_module_missing", msg="Skipping sprint doc checks")


        return None

    async def handle(self, command: CreateUOWCommand, workflow: WorkflowInstance) -> base_handler.CommandResult:
        """Create Unit of Work from sprint documents or inline work_items (CODEX/calculus)."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            sprint_docs_path=command.sprint_docs_path,
        )

        try:
            # Inline work_items (e.g. calculus tasks, CODEX-1) or parse from sprint docs
            work_items_list: List[WorkItem] = []
            objective_key: str
            objective_description: str

            if getattr(command, "work_items", None) and len(command.work_items) > 0 and command.objective_key:
                work_items_list = list(command.work_items)
                objective_key = command.objective_key
                objective_description = command.objective_description or f"Execute: {objective_key}"
            else:
                work_items_list = _parse_sprint_docs(command.sprint_docs_path)
                objective_key = f"sprint-{workflow.sprint.value}"
                objective_description = f"Execute Sprint {workflow.sprint.value} work items"

            if not work_items_list:
                log.warning("no_work_items_found")
                return base_handler.CommandResult.fail(
                    command,
                    started_at,
                    error_code="NO_WORK_ITEMS",
                    error_message=(
                        f"No work items in {command.sprint_docs_path}"
                        if command.sprint_docs_path
                        else "work_items is empty"
                    ),
                    should_retry=False,
                )

            uow = workflow.create_uow(
                objective_key=objective_key,
                objective_description=objective_description,
                work_items=work_items_list,
            )

            # Transition to WORK_DISTRIBUTING if we were in UOW_CREATING
            if workflow.state == WorkflowState.UOW_CREATING:
                workflow.transition_to(
                    WorkflowState.WORK_DISTRIBUTING,
                    reason=f"Created UOW with {len(work_items_list)} work items",
                )

            log.info(
                "uow_created",
                uow_id=str(uow.uow_id),
                work_item_count=len(work_items_list),
                new_state=workflow.state.value,
            )

            return base_handler.CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "uow_id": str(uow.uow_id),
                    "objective_key": objective_key,
                    "work_item_count": len(work_items_list),
                    "work_items": [wi.to_dict() for wi in work_items_list],
                    "state": workflow.state.value,
                },
            )

        except WorkflowInvariantViolation as e:
            log.warning("create_uow_invariant_violation", error=str(e))
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="INVARIANT_VIOLATION",
                error_message=str(e),
                should_retry=False,
            )

        except InvalidStateTransition as e:
            log.warning("create_uow_invalid_transition", error=str(e))
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="CreateUOWHandler")
            raise

        except Exception as e:
            log.exception("create_uow_error")
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="UOW_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class AssignWorkHandler(base_handler.CommandHandler[AssignWorkCommand]):
    """
    Handler for AssignWorkCommand.

    Assigns a Unit of Work to an agent for execution. The agent
    becomes responsible for completing all work items in the UOW.

    Valid States: WORK_DISTRIBUTING, WORK_EXECUTING
    Next State: WORK_EXECUTING (when all UOWs assigned)
    """

    @property
    def command_type(self) -> Type[AssignWorkCommand]:
        return AssignWorkCommand

    async def validate(self, command: AssignWorkCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate work can be assigned."""
        allowed_states = {
            WorkflowState.WORK_DISTRIBUTING,
            WorkflowState.WORK_EXECUTING,
        }

        if workflow.state not in allowed_states:
            return (
                f"Workflow must be in {[s.value for s in allowed_states]} "
                f"to assign work, currently in {workflow.state.value}"
            )

        # Must have uow_id
        if command.uow_id is None:
            return "uow_id is required"

        # Must have target agent
        if command.target_agent_id is None:
            return "target_agent_id is required"

        # Must have role
        if not command.target_agent_role:
            return "target_agent_role is required"

        # Check UOW exists
        uow_exists = any(uow.uow_id == command.uow_id for uow in workflow.units_of_work)
        if not uow_exists:
            return f"UOW not found: {command.uow_id}"

        return None

    async def handle(self, command: AssignWorkCommand, workflow: WorkflowInstance) -> base_handler.CommandResult:
        """Assign work to an agent."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            uow_id=str(command.uow_id),
            target_agent_id=str(command.target_agent_id),
            target_agent_role=command.target_agent_role,
        )

        try:
            # Assign work to agent
            workflow.assign_work(
                uow_id=command.uow_id,
                agent_id=command.target_agent_id,
                agent_role=command.target_agent_role,
            )

            # Get UOW for response data
            uow = workflow._get_uow(command.uow_id)

            # Transition to WORK_EXECUTING if all UOWs are assigned
            pending_count = workflow.pending_uow_count
            if pending_count == 0 and workflow.state == WorkflowState.WORK_DISTRIBUTING:
                workflow.transition_to(
                    WorkflowState.WORK_EXECUTING,
                    reason="All units of work assigned",
                )

            log.info(
                "work_assigned",
                uow_status=uow.status,
                pending_uow_count=pending_count,
                new_state=workflow.state.value,
            )

            return base_handler.CommandResult.ok(
                command,
                started_at,
                data={
                    "instance_id": str(workflow.instance_id),
                    "uow_id": str(command.uow_id),
                    "agent_id": str(command.target_agent_id),
                    "agent_role": command.target_agent_role,
                    "uow_status": uow.status,
                    "work_item_count": len(uow.work_items),
                    "pending_uow_count": pending_count,
                    "state": workflow.state.value,
                },
            )

        except WorkflowInvariantViolation as e:
            log.warning("assign_work_invariant_violation", error=str(e))
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="INVARIANT_VIOLATION",
                error_message=str(e),
                should_retry=False,
            )

        except InvalidStateTransition as e:
            log.warning("assign_work_invalid_transition", error=str(e))
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="INVALID_TRANSITION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="AssignWorkHandler")
            raise

        except Exception as e:
            log.exception("assign_work_error")
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="ASSIGN_ERROR",
                error_message=str(e),
                should_retry=True,
            )


class ExecuteWorkItemHandler(base_handler.CommandHandler[ExecuteWorkItemCommand]):
    """
    Handler for ExecuteWorkItemCommand.

    Executes a single work item within a UOW. Tracks progress and
    marks UOW as complete when all items are done.

    Valid States: WORK_EXECUTING
    Side Effects:
    - Starts UOW if not already started
    - Completes UOW when all items done
    - Transitions to EVALS_COLLECTING when all work complete
    """

    @property
    def command_type(self) -> Type[ExecuteWorkItemCommand]:
        return ExecuteWorkItemCommand

    async def validate(self, command: ExecuteWorkItemCommand, workflow: WorkflowInstance) -> Optional[str]:
        """Validate work item can be executed."""
        if workflow.state != WorkflowState.WORK_EXECUTING:
            return f"Workflow must be in WORK_EXECUTING state, currently in {workflow.state.value}"

        # Must have uow_id
        if command.uow_id is None:
            return "uow_id is required"

        # Must have work_item_id
        if not command.work_item_id:
            return "work_item_id is required"

        # Check UOW exists
        uow_exists = any(uow.uow_id == command.uow_id for uow in workflow.units_of_work)
        if not uow_exists:
            return f"UOW not found: {command.uow_id}"

        # STORY-122-0-002: Branch discipline enforcement
        # Block execution if not on the correct sprint branch
        sprint_id = str(workflow.sprint.value) if workflow.sprint else None
        if sprint_id:
            passed, reason = check_branch_match(sprint_id)
            if not passed:
                return f"Branch discipline violation: {reason}"

        return None

    async def handle(self, command: ExecuteWorkItemCommand, workflow: WorkflowInstance) -> base_handler.CommandResult:
        """Execute a work item using an agent."""
        started_at = datetime.now(timezone.utc)
        log = logger.bind(
            instance_id=str(workflow.instance_id),
            uow_id=str(command.uow_id),
            work_item_id=command.work_item_id,
            target_agent_id=str(command.target_agent_id) if command.target_agent_id else None,
        )

        try:
            # Get the UOW
            uow = workflow._get_uow(command.uow_id)

            # Start the UOW if not already started
            if uow.status == UOWStatus.ASSIGNED:
                workflow.start_uow(command.uow_id)
                uow = workflow._get_uow(command.uow_id)  # Re-fetch after state change
                log.info("uow_started", uow_id=str(uow.uow_id))

            # Verify UOW is in progress
            if uow.status != UOWStatus.IN_PROGRESS:
                return base_handler.CommandResult.fail(
                    command,
                    started_at,
                    error_code="INVALID_UOW_STATUS",
                    error_message=f"UOW must be in_progress to execute items, currently {uow.status.value}",
                    should_retry=False,
                )

            # Find the work item
            work_item = None
            for wi in uow.work_items:
                if wi.item_id == command.work_item_id:
                    work_item = wi
                    break

            if work_item is None:
                return base_handler.CommandResult.fail(
                    command,
                    started_at,
                    error_code="WORK_ITEM_NOT_FOUND",
                    error_message=f"Work item {command.work_item_id} not found in UOW {command.uow_id}",
                    should_retry=False,
                )

            # Load agent prompt
            from ...agents import AGENT_INDEX, parse_agent_file

            agent_name = uow.assigned_agent_role or "developers_dev"  # Default agent
            if agent_name not in AGENT_INDEX.agents:
                return base_handler.CommandResult.fail(
                    command,
                    started_at,
                    error_code="AGENT_NOT_FOUND",
                    error_message=f"Agent not found: {agent_name}",
                    should_retry=False,
                )

            metadata = AGENT_INDEX.agents[agent_name]
            agent_file_path = Path(metadata.file_path)
            _, agent_prompt = parse_agent_file(agent_file_path)

            # Execute agent using AgentExecutor
            try:
                # Dynamic import to avoid Sovereign Inversion violation
                from importlib import import_module
                executor_module = import_module("backend.sdlc.agent_executor")
                AgentExecutor = executor_module.AgentExecutor

                executor = AgentExecutor(event_spine=get_event_spine())
                task_input_dict = {
                    "work_item_id": work_item.item_id,
                    "title": work_item.title,
                    "description": work_item.description or "",
                }
                if getattr(work_item, "tier", None) is not None:
                    task_input_dict["tier"] = work_item.tier
                if getattr(work_item, "lambda_id", None) is not None:
                    task_input_dict["lambda_id"] = work_item.lambda_id
                if getattr(work_item, "primitive_id", None) is not None:
                    task_input_dict["primitive_id"] = work_item.primitive_id

                result = executor.execute_agent(
                    agent_code=agent_name,
                    agent_prompt=agent_prompt,
                    task_input=task_input_dict,
                )

                log.info(
                    "work_item_executed",
                    work_item_id=work_item.item_id,
                    work_item_title=work_item.title,
                    success=result.success,
                )

                # Record result data
                execution_data = {
                    "instance_id": str(workflow.instance_id),
                    "uow_id": str(command.uow_id),
                    "work_item_id": command.work_item_id,
                    "work_item_title": work_item.title,
                    "uow_status": uow.status,
                    "agent_id": str(command.target_agent_id) if command.target_agent_id else None,
                    "agent_name": agent_name,
                    "execution_success": result.success,
                    "execution_output": str(result.output)[:500] if result.output else None,
                    "state": workflow.state.value,
                }

                if result.success:
                    return base_handler.CommandResult.ok(command, started_at, data=execution_data)
                else:
                    return base_handler.CommandResult.fail(
                        command,
                        started_at,
                        error_code="EXECUTION_FAILED",
                        error_message=result.error_message or "Agent execution failed",
                        should_retry=True,
                    )

            except ImportError:
                # AgentExecutor not available yet - fall back to simple logging
                log.warning(
                    "agent_executor_not_available",
                    message="AgentExecutor module not found, work item logged but not executed",
                )

                return base_handler.CommandResult.ok(
                    command,
                    started_at,
                    data={
                        "instance_id": str(workflow.instance_id),
                        "uow_id": str(command.uow_id),
                        "work_item_id": command.work_item_id,
                        "work_item_title": work_item.title,
                        "uow_status": uow.status,
                        "agent_id": str(command.target_agent_id) if command.target_agent_id else None,
                        "state": workflow.state.value,
                        "note": "AgentExecutor not available - item logged only",
                    },
                )

        except WorkflowInvariantViolation as e:
            log.warning("execute_work_item_invariant_violation", error=str(e))
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="INVARIANT_VIOLATION",
                error_message=str(e),
                should_retry=False,
            )

        except asyncio.CancelledError:
            # STORY-024-003: Log and re-raise for proper cancellation propagation
            log.info("handler_cancelled", handler="ExecuteWorkItemHandler")
            raise

        except Exception as e:
            log.exception("execute_work_item_error")
            return base_handler.CommandResult.fail(
                command,
                started_at,
                error_code="EXECUTE_ERROR",
                error_message=str(e),
                should_retry=True,
            )
