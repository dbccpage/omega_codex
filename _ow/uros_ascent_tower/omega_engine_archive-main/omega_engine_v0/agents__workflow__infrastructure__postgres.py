"""
--- yaml
title: postgres
file_name: postgres.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/infrastructure/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
PostgreSQL Repository Implementations

Infrastructure layer for persisting domain objects.

STORY-025-004: All async DB operations wrapped with timeouts for scalability.
[DB-ISOLATION] All SQL constants imported from anomalon_kernel.infrastructure.persistence.queries.
[PYDANTIC-HARDENING] All JSON hydration uses Pydantic validation with StructuralDissonance errors.
"""

import json
from typing import Any, Dict, List, Optional, Union
from uuid import UUID

import asyncpg
import structlog
from pydantic import ValidationError

from anomalon_kernel.application.workflow import (
    EvalPhase,
    EvalSubmissionSchema,
    UnitOfWorkSchema,
    WorkflowState,
)
from anomalon_kernel.application.workflow.aggregates.workflow_instance import (
    EvalSubmission,
    UnitOfWork,
    WorkflowInstance,
)
from anomalon_kernel.application.workflow.events import DomainEvent
from anomalon_kernel.application.workflow.value_objects import (
    CapabilitySet,
    SprintNumber,
    ToolSet,
    UOWStatus,
    WorkItem,
)
from anomalon_kernel.domain.kernel_errors import StructuralDissonance
from anomalon_kernel.infrastructure.persistence.queries import (
    SQL_WORKFLOW_COMMAND_ENQUEUE,
    SQL_WORKFLOW_COMMAND_GET_BY_KEY,
    SQL_WORKFLOW_COMMAND_GET_PENDING,
    SQL_WORKFLOW_COMMAND_MARK_COMPLETED,
    SQL_WORKFLOW_COMMAND_MARK_DISPATCHED,
    SQL_WORKFLOW_COMMAND_MARK_FAILED_FINAL,
    SQL_WORKFLOW_COMMAND_MARK_FAILED_MAX,
    SQL_WORKFLOW_COMMAND_MARK_FAILED_RETRY,
    SQL_WORKFLOW_EVAL_UPSERT,
    SQL_WORKFLOW_EVENT_APPEND,
    SQL_WORKFLOW_EVENT_GET_BY_INSTANCE,
    SQL_WORKFLOW_EVENT_GET_BY_TYPE,
    SQL_WORKFLOW_GET_BY_ID,
    SQL_WORKFLOW_GET_BY_IDEMPOTENCY_KEY,
    SQL_WORKFLOW_GET_TYPE_BY_NAME,
    SQL_WORKFLOW_INSERT_UPDATE,
    SQL_WORKFLOW_UOW_UPSERT,
)

from ...async_utils import with_db_timeout

logger = structlog.get_logger()


def _maybe_uuid(value: Any) -> Optional[UUID]:
    """Convert a value to UUID if it's a string, pass through if already UUID or None."""
    if value is None:
        return None
    if isinstance(value, UUID):
        return value
    if isinstance(value, str):
        return UUID(value)
    return value


def _parse_uow(uow_data: Union[asyncpg.Record, Dict[str, Any]]) -> UnitOfWork:
    """Parse a UnitOfWork from either an asyncpg.Record or a dict.

    DEBT-011: Extracted from _hydrate(), _hydrate_from_json(), _hydrate_single_row()
    to eliminate ~27 lines of duplicated code per method.
    """
    # Handle both dict.get() and record["key"] access patterns
    get = uow_data.get if isinstance(uow_data, dict) else lambda k, d=None: uow_data.get(k, d)

    work_items = tuple(
        WorkItem(
            item_id=item.get("item_id", ""),
            title=item.get("title", ""),
            description=item.get("description", ""),
            required_skills=CapabilitySet.from_list(item.get("required_skills") or []),
            required_tools=ToolSet.from_list(item.get("required_tools") or []),
            suggested_role=item.get("suggested_role"),
            tier=int(item.get("tier")) if item.get("tier") is not None else None,
            lambda_id=int(item.get("lambda_id")) if item.get("lambda_id") is not None else None,
            primitive_id=str(item.get("primitive_id")) if item.get("primitive_id") is not None else None,
        )
        for item in (get("work_items") or [])
    )

    # Required fields - convert and validate
    uow_id = _maybe_uuid(get("uow_id"))
    assert uow_id is not None, "uow_id is required"
    objective_key = get("objective_key")
    assert objective_key is not None, "objective_key is required"

    return UnitOfWork(
        uow_id=uow_id,
        objective_key=objective_key,
        objective_description=get("objective_description") or "",
        work_items=work_items,
        assigned_agent_id=_maybe_uuid(get("assigned_agent_id")),
        assigned_agent_role=get("assigned_agent_role"),
        status=UOWStatus(get("status") or "pending"),
        started_at=get("started_at"),
        completed_at=get("completed_at"),
        activation_eval_id=_maybe_uuid(get("activation_eval_id")),
        deactivation_eval_id=_maybe_uuid(get("deactivation_eval_id")),
    )


def _parse_eval(eval_data: Union[asyncpg.Record, Dict[str, Any]]) -> EvalSubmission:
    """Parse an EvalSubmission from either an asyncpg.Record or a dict.

    DEBT-011: Extracted from _hydrate(), _hydrate_from_json(), _hydrate_single_row()
    to eliminate ~23 lines of duplicated code per method.
    """
    # Handle both dict.get() and record["key"] access patterns
    get = eval_data.get if isinstance(eval_data, dict) else lambda k, d=None: eval_data.get(k, d)

    # Convert dict to tuple of items for immutable EvalSubmission
    raw_json = get("eval_json") or {}
    eval_json_tuple = tuple(raw_json.items()) if isinstance(raw_json, dict) else ()

    # Convert validation_errors dict to tuple if present
    raw_errors = get("validation_errors")
    errors_tuple = tuple(raw_errors.items()) if isinstance(raw_errors, dict) else None

    # Required fields - convert and validate
    submission_id = _maybe_uuid(get("submission_id"))
    assert submission_id is not None, "submission_id is required"
    agent_id = _maybe_uuid(get("agent_id"))
    assert agent_id is not None, "agent_id is required"
    template_id = _maybe_uuid(get("template_id"))
    assert template_id is not None, "template_id is required"

    return EvalSubmission(
        submission_id=submission_id,
        agent_id=agent_id,
        eval_phase=EvalPhase(get("eval_phase")),
        template_id=template_id,
        eval_json=eval_json_tuple,
        is_valid=get("is_valid"),
        validation_errors=errors_tuple,
        written_at=get("written_at"),
        target_eval_id=_maybe_uuid(get("target_eval_id")),
    )


class PostgresWorkflowRepository:
    """Repository for WorkflowInstance aggregate."""

    def __init__(self, pool: asyncpg.Pool):
        self.pool = pool

    async def get_by_id(self, instance_id: UUID) -> Optional[WorkflowInstance]:
        """Load workflow by ID with all related entities.

        STORY-021-007: Optimized to use single query with JOINs and JSON aggregation.
        Previously used 2 queries; now uses 1 query for all data.
        STORY-025-004: Wrapped with timeout for scalability.
        """
        async with self.pool.acquire() as conn:
            row = await with_db_timeout(
                conn.fetchrow(SQL_WORKFLOW_GET_BY_ID, instance_id),
                operation="workflow_get_by_id",
            )

            if row is None:
                return None

            return self._hydrate_single_row(row)

    async def get_by_idempotency_key(self, key: str) -> Optional[WorkflowInstance]:
        """Load workflow by idempotency key.

        STORY-025-004: Wrapped with timeout.
        """
        async with self.pool.acquire() as conn:
            row = await with_db_timeout(
                conn.fetchrow(SQL_WORKFLOW_GET_BY_IDEMPOTENCY_KEY, key),
                operation="workflow_get_by_idempotency_key",
            )

            if row is None:
                return None

            return await self.get_by_id(row["instance_id"])

    async def save(self, workflow: WorkflowInstance) -> None:
        """Persist workflow state.

        STORY-025-004: Wrapped with timeout.
        """
        async with self.pool.acquire() as conn:
            async with conn.transaction():
                # Upsert main record (orchestration: workflows schema, no wf_id)
                await with_db_timeout(
                    conn.execute(
                        SQL_WORKFLOW_INSERT_UPDATE,
                        workflow.instance_id,
                        workflow.wf_typ_id,
                        workflow.sprint.value,
                        workflow.state.value,
                        workflow.state_entered_at,
                        workflow.previous_state.value if workflow.previous_state else None,
                        workflow.orchestrator_agent_id,
                        workflow.manager_agent_id,
                        workflow.correlation_id,
                        f"{workflow.wf_type_name}:{workflow.sprint.value}",
                        workflow.created_at,
                        workflow.started_at,
                        workflow.completed_at,
                        len(workflow.spawned_agents),
                        0,  # commands_issued updated elsewhere
                        len(workflow.eval_submissions),
                        workflow.error_count,
                        workflow.last_error,
                    ),
                    operation="workflow_save_main",
                )

                # Upsert units of work
                for uow in workflow.units_of_work:
                    await with_db_timeout(
                        conn.execute(
                            SQL_WORKFLOW_UOW_UPSERT,
                            uow.uow_id,
                            workflow.instance_id,
                            uow.objective_key,
                            uow.objective_description,
                            [item.to_dict() for item in uow.work_items],
                            len(uow.work_items),
                            uow.assigned_agent_id,
                            uow.assigned_agent_role,
                            uow.status,
                            uow.started_at,
                            uow.completed_at,
                            uow.activation_eval_id,
                            uow.deactivation_eval_id,
                        ),
                        operation="workflow_save_uow",
                    )

                # Upsert eval submissions
                for sub in workflow.eval_submissions:
                    # Convert tuples back to dicts for database storage
                    eval_json_dict = dict(sub.eval_json) if sub.eval_json else {}
                    errors_dict = dict(sub.validation_errors) if sub.validation_errors else None

                    await with_db_timeout(
                        conn.execute(
                            SQL_WORKFLOW_EVAL_UPSERT,
                            sub.submission_id,
                            workflow.instance_id,
                            sub.agent_id,
                            sub.eval_phase.value,
                            sub.template_id,
                            eval_json_dict,  # Convert tuple back to dict
                            sub.is_valid,
                            errors_dict,  # Convert tuple back to dict
                            sub.written_at,
                            sub.target_eval_id,
                        ),
                        operation="workflow_save_eval",
                    )

        logger.debug("workflow_saved", instance_id=str(workflow.instance_id))

    async def create(
        self,
        wf_type_name: str,
        sprint_number: str,
        orchestrator_id: Optional[UUID] = None,
    ) -> WorkflowInstance:
        """Create a new workflow instance.

        Note: Workflow data lives in orchestration DB (workflows schema).
        wf_id is deprecated; orchestration has no wf_id column.
        STORY-025-004: Wrapped with timeout.
        """
        async with self.pool.acquire() as conn:
            # Get workflow type
            wt_row = await with_db_timeout(
                conn.fetchrow(
                    SQL_WORKFLOW_GET_TYPE_BY_NAME,
                    wf_type_name,
                ),
                operation="workflow_get_type",
            )

            if wt_row is None:
                raise ValueError(f"Unknown workflow type: {wf_type_name}")

            # Create workflow instance directly (wf_id is deprecated per migration 037)
            workflow = WorkflowInstance.create(
                wf_id=None,  # Deprecated - orchestration.workflows has no wf_id
                wf_typ_id=wt_row["wf_typ_id"],
                wf_type_name=wf_type_name,
                sprint_number=sprint_number,
                orchestrator_id=orchestrator_id,
            )

            await self.save(workflow)
            return workflow

    def _hydrate(
        self,
        row: asyncpg.Record,
        uow_rows: List[asyncpg.Record],
        eval_rows: List[asyncpg.Record],
        spawn_rows: List[asyncpg.Record],
    ) -> WorkflowInstance:
        """Hydrate domain object from database rows.

        DEBT-011: Refactored to use _parse_uow() and _parse_eval() helpers.
        """
        units_of_work = [_parse_uow(uow_row) for uow_row in uow_rows]
        eval_submissions = [_parse_eval(eval_row) for eval_row in eval_rows]
        spawned_agents = [r["agent_id"] for r in spawn_rows]

        return WorkflowInstance(
            instance_id=row["instance_id"],
            wf_id=None,  # orchestration schema has no wf_id (deprecated)
            wf_typ_id=row["wf_typ_id"],
            wf_type_name=row["wf_type_name"],
            sprint=SprintNumber(row["sprint_number"]),
            state=WorkflowState(row["current_state"]),
            state_entered_at=row["state_entered_at"],
            previous_state=WorkflowState(row["previous_state"]) if row["previous_state"] else None,
            orchestrator_agent_id=row["orchestrator_agent_id"],
            manager_agent_id=row["manager_agent_id"],
            correlation_id=row["correlation_id"],
            created_at=row["created_at"],
            started_at=row["started_at"],
            completed_at=row["completed_at"],
            units_of_work=units_of_work,
            eval_submissions=eval_submissions,
            spawned_agents=spawned_agents,
            error_count=row["error_count"],
            last_error=row["last_error"],
        )

    def _hydrate_from_json(
        self,
        row: asyncpg.Record,
        child_data: asyncpg.Record,
    ) -> WorkflowInstance:
        """Hydrate domain object from main row + JSON aggregated child data.

        This is the optimized hydration method that works with the 2-query pattern.
        DEBT-011: Refactored to use _parse_uow() and _parse_eval() helpers.
        [PYDANTIC-HARDENING] Now uses Pydantic validation with StructuralDissonance errors.
        """
        raw_uows = child_data["uows"] if child_data["uows"] else []
        raw_evals = child_data["evals"] if child_data["evals"] else []
        spawned_list = list(child_data["spawned_agents"]) if child_data["spawned_agents"] else []

        # Pydantic-hardened JSON deserialization with StructuralDissonance on failure
        try:
            if isinstance(raw_uows, str):
                uow_list = json.loads(raw_uows)
            elif isinstance(raw_uows, list):
                uow_list = raw_uows
            else:
                uow_list = []
            # Validate through Pydantic schema (throws ValidationError on schema mismatch)
            _ = [UnitOfWorkSchema.model_validate(uow) for uow in uow_list]
        except (json.JSONDecodeError, TypeError) as exc:
            raise StructuralDissonance(
                message=f"Failed to parse UOW JSON: {exc}",
                source="postgres._hydrate_from_json",
                expected_schema="UnitOfWorkSchema",
                actual_data=raw_uows,
                validation_errors=[{"error": str(exc), "type": "json_parse"}],
            ) from exc
        except ValidationError as exc:
            raise StructuralDissonance(
                message=f"UOW data failed Pydantic validation: {exc.error_count()} errors",
                source="postgres._hydrate_from_json",
                expected_schema="UnitOfWorkSchema",
                actual_data=raw_uows,
                validation_errors=[dict(e) for e in exc.errors()],
            ) from exc

        try:
            if isinstance(raw_evals, str):
                eval_list = json.loads(raw_evals)
            elif isinstance(raw_evals, list):
                eval_list = raw_evals
            else:
                eval_list = []
            # Validate through Pydantic schema (throws ValidationError on schema mismatch)
            _ = [EvalSubmissionSchema.model_validate(e) for e in eval_list]
        except (json.JSONDecodeError, TypeError) as exc:
            raise StructuralDissonance(
                message=f"Failed to parse Eval JSON: {exc}",
                source="postgres._hydrate_from_json",
                expected_schema="EvalSubmissionSchema",
                actual_data=raw_evals,
                validation_errors=[{"error": str(exc), "type": "json_parse"}],
            ) from exc
        except ValidationError as exc:
            raise StructuralDissonance(
                message=f"Eval data failed Pydantic validation: {exc.error_count()} errors",
                source="postgres._hydrate_from_json",
                expected_schema="EvalSubmissionSchema",
                actual_data=raw_evals,
                validation_errors=[dict(e) for e in exc.errors()],
            ) from exc

        # Use helpers for parsing (handles dict access and UUID conversion)
        units_of_work = [_parse_uow(uow_row) for uow_row in uow_list]
        eval_submissions = [_parse_eval(eval_row) for eval_row in eval_list]
        spawned_agents = list(spawned_list)

        return WorkflowInstance(
            instance_id=row["instance_id"],
            wf_id=None,  # orchestration schema has no wf_id (deprecated)
            wf_typ_id=row["wf_typ_id"],
            wf_type_name=row["wf_type_name"],
            sprint=SprintNumber(row["sprint_number"]),
            state=WorkflowState(row["current_state"]),
            state_entered_at=row["state_entered_at"],
            previous_state=WorkflowState(row["previous_state"]) if row["previous_state"] else None,
            orchestrator_agent_id=row["orchestrator_agent_id"],
            manager_agent_id=row["manager_agent_id"],
            correlation_id=row["correlation_id"],
            created_at=row["created_at"],
            started_at=row["started_at"],
            completed_at=row["completed_at"],
            units_of_work=units_of_work,
            eval_submissions=eval_submissions,
            spawned_agents=spawned_agents,
            error_count=row["error_count"],
            last_error=row["last_error"],
        )

    def _hydrate_single_row(
        self,
        row: asyncpg.Record,
    ) -> WorkflowInstance:
        """Hydrate domain object from a single row containing all data.

        STORY-021-007: Optimized hydration for single-query pattern.
        The row contains main workflow fields plus JSON-aggregated child data.
        DEBT-011: Refactored to use _parse_uow() and _parse_eval() helpers.
        [PYDANTIC-HARDENING] Now uses Pydantic validation with StructuralDissonance errors.
        """
        raw_uows = row["uows"] if row["uows"] else []
        raw_evals = row["evals"] if row["evals"] else []
        spawned_list = list(row["spawned_agents"]) if row["spawned_agents"] else []

        # Pydantic-hardened JSON deserialization with StructuralDissonance on failure
        try:
            if isinstance(raw_uows, str):
                uow_list = json.loads(raw_uows)
            elif isinstance(raw_uows, list):
                uow_list = raw_uows
            else:
                uow_list = []
            # Validate through Pydantic schema (throws ValidationError on schema mismatch)
            _ = [UnitOfWorkSchema.model_validate(uow) for uow in uow_list]
        except (json.JSONDecodeError, TypeError) as exc:
            raise StructuralDissonance(
                message=f"Failed to parse UOW JSON: {exc}",
                source="postgres._hydrate_single_row",
                expected_schema="UnitOfWorkSchema",
                actual_data=raw_uows,
                validation_errors=[{"error": str(exc), "type": "json_parse"}],
            ) from exc
        except ValidationError as exc:
            raise StructuralDissonance(
                message=f"UOW data failed Pydantic validation: {exc.error_count()} errors",
                source="postgres._hydrate_single_row",
                expected_schema="UnitOfWorkSchema",
                actual_data=raw_uows,
                validation_errors=[dict(e) for e in exc.errors()],
            ) from exc

        try:
            if isinstance(raw_evals, str):
                eval_list = json.loads(raw_evals)
            elif isinstance(raw_evals, list):
                eval_list = raw_evals
            else:
                eval_list = []
            # Validate through Pydantic schema (throws ValidationError on schema mismatch)
            _ = [EvalSubmissionSchema.model_validate(e) for e in eval_list]
        except (json.JSONDecodeError, TypeError) as exc:
            raise StructuralDissonance(
                message=f"Failed to parse Eval JSON: {exc}",
                source="postgres._hydrate_single_row",
                expected_schema="EvalSubmissionSchema",
                actual_data=raw_evals,
                validation_errors=[{"error": str(exc), "type": "json_parse"}],
            ) from exc
        except ValidationError as exc:
            raise StructuralDissonance(
                message=f"Eval data failed Pydantic validation: {exc.error_count()} errors",
                source="postgres._hydrate_single_row",
                expected_schema="EvalSubmissionSchema",
                actual_data=raw_evals,
                validation_errors=[dict(e) for e in exc.errors()],
            ) from exc

        # Use helpers for parsing (handles dict access and UUID conversion)
        units_of_work = [_parse_uow(uow_row) for uow_row in uow_list]
        eval_submissions = [_parse_eval(eval_row) for eval_row in eval_list]
        spawned_agents = list(spawned_list)

        return WorkflowInstance(
            instance_id=row["instance_id"],
            wf_id=None,  # orchestration schema has no wf_id (deprecated)
            wf_typ_id=row["wf_typ_id"],
            wf_type_name=row["wf_type_name"],
            sprint=SprintNumber(row["sprint_number"]),
            state=WorkflowState(row["current_state"]),
            state_entered_at=row["state_entered_at"],
            previous_state=WorkflowState(row["previous_state"]) if row["previous_state"] else None,
            orchestrator_agent_id=row["orchestrator_agent_id"],
            manager_agent_id=row["manager_agent_id"],
            correlation_id=row["correlation_id"],
            created_at=row["created_at"],
            started_at=row["started_at"],
            completed_at=row["completed_at"],
            units_of_work=units_of_work,
            eval_submissions=eval_submissions,
            spawned_agents=spawned_agents,
            error_count=row["error_count"],
            last_error=row["last_error"],
        )


class PostgresCommandRepository:
    """Repository for command queue operations.

    STORY-025-004: All methods wrapped with timeouts.
    """

    def __init__(self, pool: asyncpg.Pool):
        self.pool = pool

    async def enqueue(
        self,
        instance_id: UUID,
        command_type: str,
        payload: dict,
        target_agent_id: Optional[UUID] = None,
        target_agent_role: Optional[str] = None,
    ) -> UUID:
        """Enqueue a command."""
        async with self.pool.acquire() as conn:
            row = await with_db_timeout(
                conn.fetchrow(
                    SQL_WORKFLOW_COMMAND_ENQUEUE,
                    instance_id,
                    command_type,
                    payload,
                    target_agent_id,
                    target_agent_role,
                ),
                operation="command_enqueue",
            )
            return row["command_id"]

    async def get_pending(
        self,
        instance_id: Optional[UUID] = None,
        limit: int = 10,
    ) -> List[Dict[str, Any]]:
        """Get pending commands ready for execution."""
        async with self.pool.acquire() as conn:
            rows = await with_db_timeout(
                conn.fetch(
                    SQL_WORKFLOW_COMMAND_GET_PENDING,
                    instance_id,
                    limit,
                ),
                operation="command_get_pending",
            )
            return [dict(r) for r in rows]

    async def get_by_idempotency_key(self, key: str) -> Optional[Dict[str, Any]]:
        """Get command by idempotency key."""
        async with self.pool.acquire() as conn:
            row = await with_db_timeout(
                conn.fetchrow(
                    SQL_WORKFLOW_COMMAND_GET_BY_KEY,
                    key,
                ),
                operation="command_get_by_key",
            )
            return dict(row) if row else None

    async def mark_dispatched(self, command_id: UUID) -> None:
        """Mark command as dispatched."""
        async with self.pool.acquire() as conn:
            await with_db_timeout(
                conn.execute(
                    SQL_WORKFLOW_COMMAND_MARK_DISPATCHED,
                    command_id,
                ),
                operation="command_mark_dispatched",
            )

    async def mark_completed(
        self,
        command_id: UUID,
        result: Optional[Dict[str, Any]] = None,
    ) -> None:
        """Mark command as completed."""
        async with self.pool.acquire() as conn:
            await with_db_timeout(
                conn.execute(
                    SQL_WORKFLOW_COMMAND_MARK_COMPLETED,
                    command_id,
                    result,
                ),
                operation="command_mark_completed",
            )

    async def mark_failed(
        self,
        command_id: UUID,
        error_code: str,
        error_message: str,
        should_retry: bool = True,
    ) -> None:
        """Mark command as failed."""
        async with self.pool.acquire() as conn:
            if should_retry:
                await with_db_timeout(
                    conn.execute(
                        SQL_WORKFLOW_COMMAND_MARK_FAILED_RETRY,
                        command_id,
                        error_code,
                        error_message,
                    ),
                    operation="command_mark_retry",
                )
                # Check if max attempts reached
                await with_db_timeout(
                    conn.execute(
                        SQL_WORKFLOW_COMMAND_MARK_FAILED_MAX,
                        command_id,
                    ),
                    operation="command_check_max_attempts",
                )
            else:
                await with_db_timeout(
                    conn.execute(
                        SQL_WORKFLOW_COMMAND_MARK_FAILED_FINAL,
                        command_id,
                        error_code,
                        error_message,
                    ),
                    operation="command_mark_failed",
                )


class PostgresEventStore:
    """Event store for domain events.

    STORY-025-004: All methods wrapped with timeouts.
    """

    def __init__(self, pool: asyncpg.Pool):
        self.pool = pool

    async def append_events(
        self,
        instance_id: UUID,
        events: List[DomainEvent],
        causation_id: Optional[UUID] = None,
    ) -> None:
        """Append events to the store."""
        async with self.pool.acquire() as conn:
            for event in events:
                await with_db_timeout(
                    conn.execute(
                        SQL_WORKFLOW_EVENT_APPEND,
                        instance_id,
                        event.event_type,
                        event.to_payload(),
                        causation_id,
                    ),
                    operation="event_append",
                )

    async def get_events(
        self,
        instance_id: UUID,
        after_sequence: int = 0,
    ) -> List[Dict[str, Any]]:
        """Get events for a workflow instance."""
        async with self.pool.acquire() as conn:
            rows = await with_db_timeout(
                conn.fetch(
                    SQL_WORKFLOW_EVENT_GET_BY_INSTANCE,
                    instance_id,
                    after_sequence,
                ),
                operation="event_get_by_instance",
            )
            return [dict(r) for r in rows]

    async def get_events_by_type(
        self,
        event_type: str,
        limit: int = 100,
    ) -> List[Dict[str, Any]]:
        """Get events by type across all workflows."""
        async with self.pool.acquire() as conn:
            rows = await with_db_timeout(
                conn.fetch(
                    SQL_WORKFLOW_EVENT_GET_BY_TYPE,
                    event_type,
                    limit,
                ),
                operation="event_get_by_type",
            )
            return [dict(r) for r in rows]


class PostgresAgentRepository:
    """Repository for agent operations.

    STORY-025-004: All methods wrapped with timeouts.
    """

    def __init__(self, pool: asyncpg.Pool):
        self.pool = pool

    async def get_by_id(self, agent_id: UUID) -> Optional[Dict[str, Any]]:
        """Get agent by ID."""
        async with self.pool.acquire() as conn:
            row = await with_db_timeout(
                conn.fetchrow(
                    """
                SELECT agent_id, agent_name, description, path, created_at
                FROM agents.agents
                WHERE agent_id = $1
            """,
                    agent_id,
                ),
                operation="agent_get_by_id",
            )
            return dict(row) if row else None

    async def find_by_name(self, name: str) -> Optional[Dict[str, Any]]:
        """Find agent by name."""
        async with self.pool.acquire() as conn:
            row = await with_db_timeout(
                conn.fetchrow(
                    """
                SELECT agent_id, agent_name, description, path, created_at
                FROM agents.agents
                WHERE agent_name = $1
            """,
                    name,
                ),
                operation="agent_find_by_name",
            )
            return dict(row) if row else None

    async def find_matching(
        self,
        required_capabilities: Optional[List[str]] = None,
        required_tools: Optional[List[str]] = None,
        required_role: Optional[str] = None,
        exclude_agents: Optional[List[UUID]] = None,
        limit: int = 10,
    ) -> List[Dict[str, Any]]:
        """Find agents matching requirements.

        Uses JOIN-based matching with capability/tool name arrays.
        Replaces the deprecated bitmap-based matching.
        """
        async with self.pool.acquire() as conn:
            rows = await with_db_timeout(
                conn.fetch(
                    """
                SELECT * FROM agents.find_matching_agents($1, $2, $3, $4, $5)
            """,
                    required_capabilities or [],
                    required_tools or [],
                    required_role,
                    exclude_agents or [],
                    limit,
                ),
                operation="agent_find_matching",
            )
            return [dict(r) for r in rows]
