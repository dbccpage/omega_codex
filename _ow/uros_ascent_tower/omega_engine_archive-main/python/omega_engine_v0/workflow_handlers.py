"""
--- yaml
title: workflow_handlers
file_name: workflow_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import asyncio
import json
from typing import Any
from uuid import UUID

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..async_utils import with_db_timeout
from ..database import get_async_pool, get_orchestration_pool
from ..errors import (
    database_unavailable_error,
    error_response,
    internal_error,
    not_found_error,
    required_field_error,
)


async def _start_workflow_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for starting workflow, returning a Result."""
    wf_type = arguments.get("workflow_type", "sprint_planning")
    sprint_number = arguments.get("sprint_number")

    if not sprint_number:
        return Ok(error_response(required_field_error("sprint_number")))

    pool = await get_orchestration_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        async with pool.acquire() as conn:
            # Create workflow using the database function (returns instance_id UUID)
            instance_id = await with_db_timeout(
                conn.fetchval(
                    """
                    SELECT workflows.start_workflow_instance($1, $2)
                """,
                    wf_type,
                    sprint_number,
                ),
                operation="start_workflow_instance",
            )

            if instance_id is None:
                return Ok(error_response(not_found_error("workflow", wf_type)))

            result = {
                "instance_id": str(instance_id),
                "workflow_type": wf_type,
                "sprint_number": sprint_number,
                "status": "pending",
                "message": f"Workflow {wf_type} started for sprint {sprint_number}",
            }

            return Ok([TextContent(type="text", text=json.dumps(result, indent=2))])

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error starting workflow: {e}")


async def handle_start_workflow(arguments: dict[str, Any]) -> list[TextContent]:
    """Start a new workflow instance (orchestration DB, workflows schema)."""
    result = await _start_workflow_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _get_workflow_status_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for getting workflow status, returning a Result."""
    instance_id = arguments.get("instance_id")

    if not instance_id:
        return Ok(error_response(required_field_error("instance_id")))

    pool = await get_orchestration_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        instance_uuid = UUID(instance_id)
        async with pool.acquire() as conn:
            row = await with_db_timeout(
                conn.fetchrow(
                    """
                    SELECT * FROM workflows.v_workflow_status
                    WHERE instance_id = $1
                """,
                    instance_uuid,
                ),
                operation="get_workflow_status",
            )

            if row is None:
                return Ok(error_response(not_found_error("workflow", instance_id)))

            result = {
                "instance_id": str(row["instance_id"]),
                "workflow_type": row.get("wf_type_name", row.get("wf_name")),
                "sprint_number": row.get("sprint_number"),
                "current_state": row.get("current_state"),
                "state_entered_at": row["state_entered_at"].isoformat() if row.get("state_entered_at") else None,
                "agents_spawned": row.get("agents_spawned", 0),
                "evals_collected": row.get("evals_collected", 0),
                "error_count": row.get("error_count", 0),
            }

            return Ok([TextContent(type="text", text=json.dumps(result, indent=2))])

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error getting workflow status: {e}")


async def handle_get_workflow_status(arguments: dict[str, Any]) -> list[TextContent]:
    """Get current workflow status (orchestration DB, workflows.v_workflow_status)."""
    result = await _get_workflow_status_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _find_matching_agent_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for finding matching agent, returning a Result.

    Uses JOIN-based matching with capability/tool name arrays.
    The old bitmap parameters (integers) are deprecated but still accepted
    for backwards compatibility - they are converted to empty arrays.
    """
    # Support both old bitmap format (int) and new array format
    raw_caps = arguments.get("required_capabilities", [])
    raw_tools = arguments.get("required_tools", [])

    # Convert old bitmap format to empty array (bitmap values are ignored)
    required_capabilities = raw_caps if isinstance(raw_caps, list) else []
    required_tools = raw_tools if isinstance(raw_tools, list) else []

    required_role = arguments.get("required_role")
    limit = arguments.get("limit", 5)

    pool = await get_async_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        async with pool.acquire() as conn:
            rows = await with_db_timeout(
                conn.fetch(
                    """
                    SELECT * FROM agents.find_matching_agents($1, $2, $3, $4, $5)
                """,
                    required_capabilities,
                    required_tools,
                    required_role,
                    [],
                    limit,
                ),
                operation="find_matching_agents",
            )

            results = []
            for row in rows:
                results.append(
                    {
                        "agent_id": str(row["agent_id"]),
                        "agent_name": row["agent_name"],
                        "capability_match": float(row.get("capability_match", 0)),
                        "tool_match": float(row.get("tool_match", 0)),
                        "role_match": bool(row.get("role_match", False)),
                        "overall_score": float(row.get("overall_score", 0)),
                    }
                )

            return Ok(
                [
                    TextContent(
                        type="text",
                        text=json.dumps(
                            {
                                "matches": results,
                                "count": len(results),
                            },
                            indent=2,
                        ),
                    )
                ]
            )

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error finding matching agent: {e}")


async def handle_find_matching_agent(arguments: dict[str, Any]) -> list[TextContent]:
    """Find best matching agent for requirements."""
    result = await _find_matching_agent_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _submit_workflow_eval_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for submitting workflow evaluation, returning a Result."""
    instance_id = arguments.get("instance_id")
    agent_id = arguments.get("agent_id")
    eval_phase = arguments.get("eval_phase")  # "activation" or "deactivation"
    template_id = arguments.get("template_id")
    eval_json = arguments.get("eval_json", {})

    # Validate required fields
    missing = [f for f in ["instance_id", "agent_id", "eval_phase"] if not arguments.get(f)]
    if missing:
        return Ok(error_response(required_field_error(", ".join(missing))))

    pool = await get_orchestration_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        async with pool.acquire() as conn:
            from uuid import uuid4

            submission_id = uuid4()
            payload_json = {
                "submission_id": str(submission_id),
                "agent_id": agent_id,
                "eval_phase": eval_phase,
            }

            await with_db_timeout(
                conn.execute(
                    """
                    INSERT INTO workflows.workflow_eval_submissions (
                        submission_id, instance_id, agent_id, eval_phase,
                        template_id, eval_json
                    ) VALUES ($1, $2, $3, $4, $5, $6)
                """,
                    submission_id,
                    UUID(instance_id),
                    UUID(agent_id),
                    eval_phase,
                    UUID(template_id) if template_id else None,
                    eval_json,
                ),
                operation="insert_workflow_eval",
            )

            # Log the event (workflows.log_workflow_event expects jsonb)
            await with_db_timeout(
                conn.execute(
                    """
                    SELECT workflows.log_workflow_event($1, $2, $3, $4)
                """,
                    UUID(instance_id),
                    "EvalSubmitted",
                    payload_json,
                    None,
                ),
                operation="log_workflow_event",
            )

            return Ok(
                [
                    TextContent(
                        type="text",
                        text=json.dumps(
                            {
                                "submission_id": str(submission_id),
                                "instance_id": instance_id,
                                "agent_id": agent_id,
                                "eval_phase": eval_phase,
                                "status": "submitted",
                            },
                            indent=2,
                        ),
                    )
                ]
            )

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error submitting workflow eval: {e}")


async def handle_submit_workflow_eval(arguments: dict[str, Any]) -> list[TextContent]:
    """Submit an evaluation for a workflow."""
    result = await _submit_workflow_eval_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _enqueue_workflow_command_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for enqueueing workflow command, returning a Result."""
    instance_id = arguments.get("instance_id")
    command_type = arguments.get("command_type")
    payload = arguments.get("payload", {})
    target_agent_id = arguments.get("target_agent_id")
    target_agent_role = arguments.get("target_agent_role")

    # Validate required fields
    missing = [f for f in ["instance_id", "command_type"] if not arguments.get(f)]
    if missing:
        return Ok(error_response(required_field_error(", ".join(missing))))

    pool = await get_orchestration_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        import hashlib
        from uuid import uuid4

        command_id = uuid4()
        # Generate idempotency key from instance + command_type + payload hash
        payload_str = json.dumps(payload, sort_keys=True)
        payload_hash = hashlib.sha256(payload_str.encode()).hexdigest()[:16]
        idempotency_key = f"{instance_id}:{command_type}:{payload_hash}"

        async with pool.acquire() as conn:
            await with_db_timeout(
                conn.execute(
                    """
                    INSERT INTO workflows.workflow_commands (
                        command_id, instance_id, command_type,
                        target_agent_id, target_agent_role,
                        idempotency_key, payload, status
                    ) VALUES ($1, $2, $3, $4, $5, $6, $7, 'pending')
                    ON CONFLICT (idempotency_key) DO NOTHING
                """,
                    command_id,
                    UUID(instance_id),
                    command_type,
                    UUID(target_agent_id) if target_agent_id else None,
                    target_agent_role,
                    idempotency_key,
                    json.dumps(payload),
                ),
                operation="enqueue_workflow_command",
            )

            return Ok(
                [
                    TextContent(
                        type="text",
                        text=json.dumps(
                            {
                                "command_id": str(command_id),
                                "instance_id": instance_id,
                                "command_type": command_type,
                                "idempotency_key": idempotency_key,
                                "status": "pending",
                            },
                            indent=2,
                        ),
                    )
                ]
            )

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error enqueueing workflow command: {e}")


async def handle_enqueue_workflow_command(arguments: dict[str, Any]) -> list[TextContent]:
    """Enqueue a command for execution."""
    result = await _enqueue_workflow_command_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _get_pending_workflow_commands_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for getting pending workflow commands, returning a Result."""
    instance_id = arguments.get("instance_id")
    limit = arguments.get("limit", 10)

    pool = await get_orchestration_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        async with pool.acquire() as conn:
            if instance_id:
                rows = await with_db_timeout(
                    conn.fetch(
                        """
                        SELECT command_id, instance_id, command_type, status,
                               attempt_count, scheduled_at, target_agent_role
                        FROM workflows.workflow_commands
                        WHERE instance_id = $1 AND status = 'pending'
                        ORDER BY scheduled_at
                        LIMIT $2
                    """,
                        UUID(instance_id),
                        limit,
                    ),
                    operation="get_pending_commands_by_instance",
                )
            else:
                rows = await with_db_timeout(
                    conn.fetch(
                        """
                        SELECT command_id, instance_id, command_type, status,
                               attempt_count, scheduled_at, target_agent_role
                        FROM workflows.workflow_commands
                        WHERE status = 'pending'
                        ORDER BY scheduled_at
                        LIMIT $1
                    """,
                        limit,
                    ),
                    operation="get_all_pending_commands",
                )

            commands = []
            for row in rows:
                commands.append(
                    {
                        "command_id": str(row["command_id"]),
                        "instance_id": str(row["instance_id"]),
                        "command_type": row["command_type"],
                        "status": row["status"],
                        "attempt_count": row["attempt_count"],
                        "scheduled_at": row["scheduled_at"].isoformat() if row["scheduled_at"] else None,
                    }
                )

            return Ok(
                [
                    TextContent(
                        type="text",
                        text=json.dumps(
                            {
                                "commands": commands,
                                "count": len(commands),
                            },
                            indent=2,
                        ),
                    )
                ]
            )

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error getting pending workflow commands: {e}")


async def handle_get_pending_workflow_commands(arguments: dict[str, Any]) -> list[TextContent]:
    """Get pending commands in the queue."""
    result = await _get_pending_workflow_commands_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _get_workflow_events_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for getting workflow events, returning a Result."""
    instance_id = arguments.get("instance_id")
    after_sequence = arguments.get("after_sequence", 0)
    limit = arguments.get("limit", 50)

    if not instance_id:
        return Ok(error_response(required_field_error("instance_id")))

    pool = await get_orchestration_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        async with pool.acquire() as conn:
            rows = await with_db_timeout(
                conn.fetch(
                    """
                    SELECT event_id, event_type, sequence_num, payload, occurred_at
                    FROM workflows.workflow_events
                    WHERE instance_id = $1 AND sequence_num > $2
                    ORDER BY sequence_num
                    LIMIT $3
                """,
                    UUID(instance_id),
                    after_sequence,
                    limit,
                ),
                operation="get_workflow_events",
            )

            events = []
            for row in rows:
                events.append(
                    {
                        "event_id": str(row["event_id"]),
                        "event_type": row["event_type"],
                        "sequence_num": row["sequence_num"],
                        "payload": row["payload"],
                        "occurred_at": row["occurred_at"].isoformat(),
                    }
                )

            return Ok(
                [
                    TextContent(
                        type="text",
                        text=json.dumps(
                            {
                                "events": events,
                                "count": len(events),
                            },
                            indent=2,
                        ),
                    )
                ]
            )

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error getting workflow events: {e}")


async def handle_get_workflow_events(arguments: dict[str, Any]) -> list[TextContent]:
    """Get event history for a workflow."""
    result = await _get_workflow_events_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _create_daily_sprint_logic(
    arguments: dict[str, Any],
) -> Result[list[TextContent], str]:
    """Core logic for creating daily sprint, returning a Result."""
    work_items = arguments.get("work_items", [])
    sprint_prefix = arguments.get("sprint_prefix", "DAILY")

    if not work_items:
        return Ok(error_response(required_field_error("work_items")))

    pool = await get_orchestration_pool()
    if pool is None:
        return Ok(error_response(database_unavailable_error()))

    try:
        from datetime import datetime

        # Generate daily sprint number
        date_part = datetime.now().strftime("%Y%m%d")
        sprint_number = f"{sprint_prefix}-{date_part}"

        async with pool.acquire() as conn:
            # Start the workflow (returns instance_id UUID)
            instance_id = await with_db_timeout(
                conn.fetchval(
                    """
                    SELECT workflows.start_workflow_instance('daily_intake', $1)
                """,
                    sprint_number,
                ),
                operation="start_daily_sprint_workflow",
            )

            if instance_id is None:
                return Err(
                    f"start_workflow_instance returned NULL for sprint_number={sprint_number!r}"
                )

            # Create UOW entries for each work item
            from uuid import uuid4

            uow_ids = []
            for i, item in enumerate(work_items):
                uow_id = uuid4()
                objective_key = f"DAILY-{i + 1:03d}"

                await with_db_timeout(
                    conn.execute(
                        """
                        INSERT INTO workflows.workflow_unit_of_work (
                            uow_id, instance_id, objective_key, objective_description,
                            work_items, work_items_count, status
                        ) VALUES ($1, $2, $3, $4, $5, $6, 'pending')
                    """,
                        uow_id,
                        instance_id,
                        objective_key,
                        item if isinstance(item, str) else item.get("description", ""),
                        [
                            {
                                "item_id": objective_key,
                                "title": item if isinstance(item, str) else item.get("title", ""),
                                "description": item if isinstance(item, str) else item.get("description", ""),
                            }
                        ],
                        1,
                    ),
                    operation=f"insert_uow_{objective_key}",
                )
                uow_ids.append(str(uow_id))

            return Ok(
                [
                    TextContent(
                        type="text",
                        text=json.dumps(
                            {
                                "instance_id": str(instance_id),
                                "sprint_number": sprint_number,
                                "work_items_count": len(work_items),
                                "uow_ids": uow_ids,
                                "status": "created",
                            },
                            indent=2,
                        ),
                    )
                ]
            )

    except asyncio.CancelledError:
        raise  # Always re-raise CancelledError
    except Exception as e:
        return Err(f"Error creating daily sprint: {e}")


async def handle_create_daily_sprint(arguments: dict[str, Any]) -> list[TextContent]:
    """Create a daily sprint bundling work items."""
    result = await _create_daily_sprint_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))
