"""
--- yaml
title: spawn_handlers
file_name: spawn_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Spawn-related MCP tool handlers.

STORY-038-001: Handles spawn_subagent and update_subagent_status tools
for recursive cognition patterns with lineage tracking.

These tools allow Claude Code to spawn subagents with parent-child
relationship tracking and depth metrics.
"""

from datetime import datetime, timezone
from typing import Any
from uuid import UUID, uuid4

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..database import get_db_pool, is_database_available
from ..errors import (
    database_unavailable_error,
    error_response,
    invalid_value_error,
    not_found_error,
    required_field_error,
)


async def _spawn_subagent_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for spawn_subagent, returning a Result."""
    agent_name = arguments.get("agent_name")
    if not agent_name:
        return Err("agent_name is required")

    # Optional parent tracking
    parent_invocation_id = arguments.get("parent_invocation_id")
    parent_agent_name = arguments.get("parent_agent_name")

    # Task context
    task_description = arguments.get("task_description")
    task_code = arguments.get("task_code")
    sprint_id = arguments.get("sprint_id")
    session_id = arguments.get("session_id")
    agent_type = arguments.get("agent_type", "subagent")

    if not is_database_available():
        invocation_id = str(uuid4())
        return Ok([
            TextContent(
                type="text",
                text=(
                    f"Spawned subagent (no DB persistence):\n"
                    f"  invocation_id: {invocation_id}\n"
                    f"  agent_name: {agent_name}\n"
                    f"  status: spawned\n"
                    f"  depth: unknown\n"
                    f"  warning: Database unavailable, lineage not tracked"
                ),
            )
        ])

    pool = await get_db_pool()

    async with pool.acquire() as conn:
        # Calculate depth and lineage path
        depth = 0
        lineage_path = agent_name

        if parent_invocation_id:
            # Fetch parent info
            parent_row = await conn.fetchrow(
                """
                SELECT depth, lineage_path, agent_name
                FROM agents.subagent_invocations
                WHERE invocation_id = $1
                """,
                UUID(parent_invocation_id),
            )
            if parent_row:
                depth = parent_row["depth"] + 1
                parent_path = parent_row["lineage_path"] or parent_row["agent_name"]
                lineage_path = f"{parent_path} > {agent_name}"
                if not parent_agent_name:
                    parent_agent_name = parent_row["agent_name"]

        # Insert the invocation record
        invocation_id = await conn.fetchval(
            """
            INSERT INTO agents.subagent_invocations (
                parent_invocation_id,
                parent_agent_name,
                agent_name,
                agent_type,
                depth,
                lineage_path,
                task_description,
                task_code,
                sprint_id,
                session_id,
                status,
                spawned_at
            ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, 'spawned', NOW())
            RETURNING invocation_id
            """,
            UUID(parent_invocation_id) if parent_invocation_id else None,
            parent_agent_name,
            agent_name,
            agent_type,
            depth,
            lineage_path,
            task_description,
            task_code,
            sprint_id,
            session_id,
        )

    # Format response
    result_lines = [
        "Subagent spawned successfully:",
        f"  invocation_id: {invocation_id}",
        f"  agent_name: {agent_name}",
        f"  agent_type: {agent_type}",
        f"  depth: {depth}",
        f"  lineage_path: {lineage_path}",
        "  status: spawned",
    ]

    if task_code:
        result_lines.append(f"  task_code: {task_code}")
    if sprint_id:
        result_lines.append(f"  sprint_id: {sprint_id}")

    return Ok([TextContent(type="text", text="\n".join(result_lines))])


async def handle_spawn_subagent(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle spawn_subagent MCP tool call."""
    result = await _spawn_subagent_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(required_field_error("agent_name"))


async def _update_subagent_status_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for update_subagent_status, returning a Result."""
    invocation_id = arguments.get("invocation_id")
    status = arguments.get("status")

    if not invocation_id:
        return Err("invocation_id is required")

    if not status:
        return Err("status is required")

    valid_statuses = {"running", "completed", "failed"}
    if status not in valid_statuses:
        return Err(f"Invalid status: {status}. Valid: {list(valid_statuses)}")

    result_summary = arguments.get("result_summary")
    error_message = arguments.get("error_message")

    if not is_database_available():
        return Ok([
            TextContent(
                type="text",
                text=f"Status update skipped (no DB): {invocation_id} -> {status}",
            )
        ])

    pool = await get_db_pool()

    async with pool.acquire() as conn:
        completed_at = None
        if status in {"completed", "failed"}:
            completed_at = datetime.now(timezone.utc)

        db_result = await conn.execute(
            """
            UPDATE agents.subagent_invocations
            SET status = $2,
                result_summary = COALESCE($3, result_summary),
                error_message = COALESCE($4, error_message),
                completed_at = COALESCE($5, completed_at)
            WHERE invocation_id = $1
            """,
            UUID(invocation_id),
            status,
            result_summary,
            error_message,
            completed_at,
        )

        if db_result == "UPDATE 0":
            return Err(f"Invocation not found: {invocation_id}")

    result_lines = [
        "Subagent status updated:",
        f"  invocation_id: {invocation_id}",
        f"  status: {status}",
    ]

    if result_summary:
        result_lines.append(f"  result_summary: {result_summary}")
    if error_message:
        result_lines.append(f"  error_message: {error_message}")
    if completed_at:
        result_lines.append(f"  completed_at: {completed_at.isoformat()}")

    return Ok([TextContent(type="text", text="\n".join(result_lines))])


async def handle_update_subagent_status(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle update_subagent_status MCP tool call."""
    result = await _update_subagent_status_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    if result.error == "invocation_id is required":
        return error_response(required_field_error("invocation_id"))
    if result.error == "status is required":
        return error_response(required_field_error("status"))
    if "Invalid status" in result.error:
        return error_response(invalid_value_error("status", arguments.get("status", ""), ["running", "completed", "failed"]))
    if "not found" in result.error:
        return error_response(not_found_error("invocation", arguments.get("invocation_id", "")))
    return [TextContent(type="text", text=f"Error: {result.error}")]


async def _get_subagent_lineage_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for get_subagent_lineage, returning a Result."""
    invocation_id = arguments.get("invocation_id")

    if not invocation_id:
        return Err("invocation_id is required")

    include_descendants = arguments.get("include_descendants", False)

    if not is_database_available():
        return Err("Database unavailable")

    pool = await get_db_pool()

    async with pool.acquire() as conn:
        row = await conn.fetchrow(
            """
            SELECT invocation_id, parent_invocation_id, parent_agent_name,
                   agent_name, agent_type, depth, lineage_path,
                   task_description, task_code, sprint_id, status,
                   spawned_at, completed_at
            FROM agents.subagent_invocations
            WHERE invocation_id = $1
            """,
            UUID(invocation_id),
        )

        if not row:
            return Err(f"Invocation not found: {invocation_id}")

        result_lines = [
            f"# Lineage for {row['agent_name']}",
            "",
            f"**Invocation ID**: {row['invocation_id']}",
            f"**Status**: {row['status']}",
            f"**Depth**: {row['depth']}",
            f"**Lineage Path**: {row['lineage_path'] or 'root'}",
            "",
        ]

        if row["task_description"]:
            result_lines.append(f"**Task**: {row['task_description']}")
        if row["task_code"]:
            result_lines.append(f"**Task Code**: {row['task_code']}")
        if row["sprint_id"]:
            result_lines.append(f"**Sprint**: {row['sprint_id']}")

        result_lines.extend(["", f"**Spawned At**: {row['spawned_at'].isoformat()}"])

        if row["completed_at"]:
            result_lines.append(f"**Completed At**: {row['completed_at'].isoformat()}")

        if include_descendants:
            descendants = await conn.fetch(
                """
                WITH RECURSIVE tree AS (
                    SELECT invocation_id, agent_name, depth, status
                    FROM agents.subagent_invocations
                    WHERE parent_invocation_id = $1
                    UNION ALL
                    SELECT si.invocation_id, si.agent_name, si.depth, si.status
                    FROM agents.subagent_invocations si
                    JOIN tree t ON si.parent_invocation_id = t.invocation_id
                )
                SELECT * FROM tree ORDER BY depth, agent_name
                """,
                UUID(invocation_id),
            )

            if descendants:
                result_lines.extend(["", "## Descendants", ""])
                for desc in descendants:
                    indent = "  " * (desc["depth"] - row["depth"])
                    result_lines.append(
                        f"{indent}- {desc['agent_name']} (depth={desc['depth']}, status={desc['status']})"
                    )

    return Ok([TextContent(type="text", text="\n".join(result_lines))])


async def handle_get_subagent_lineage(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_subagent_lineage MCP tool call."""
    result = await _get_subagent_lineage_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    if result.error == "invocation_id is required":
        return error_response(required_field_error("invocation_id"))
    if result.error == "Database unavailable":
        return error_response(database_unavailable_error())
    if "not found" in result.error:
        return error_response(not_found_error("invocation", arguments.get("invocation_id", "")))
    return [TextContent(type="text", text=f"Error: {result.error}")]
