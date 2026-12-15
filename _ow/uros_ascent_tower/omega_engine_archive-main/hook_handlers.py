"""
--- yaml
title: hook_handlers
file_name: hook_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Hook assignment MCP tool handlers.

STORY-038-002: Handles register_hooks, unregister_hooks, and get_agent_hooks tools
for per-agent per-session hook binding.

These tools allow Claude Code to register lifecycle hooks (PreToolUse,
PostToolUse, Stop) scoped to specific agents and sessions.
"""

from datetime import datetime
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..database import get_db_pool, is_database_available
from ..errors import (
    database_unavailable_error,
    error_response,
    required_field_error,
    validation_error,
)


async def _register_hooks_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for register_hooks, returning a Result."""
    agent_name = arguments.get("agent_name")
    hook_names = arguments.get("hook_names")

    if not agent_name:
        return Err("agent_name is required")

    if not hook_names:
        return Err("hook_names is required")

    if not isinstance(hook_names, list):
        hook_names = [hook_names]

    # Optional parameters
    session_id = arguments.get("session_id")
    priority = arguments.get("priority", 0)
    config = arguments.get("config")
    assigned_by = arguments.get("assigned_by")
    expires_at_str = arguments.get("expires_at")

    expires_at = None
    if expires_at_str:
        try:
            expires_at = datetime.fromisoformat(expires_at_str.replace("Z", "+00:00"))
        except ValueError:
            return Err("expires_at must be ISO 8601 format")

    if not is_database_available():
        return Ok(
            [
                TextContent(
                    type="text",
                    text=(
                        f"Hook registration skipped (no DB persistence):\n"
                        f"  agent_name: {agent_name}\n"
                        f"  hooks: {', '.join(hook_names)}\n"
                        f"  warning: Database unavailable"
                    ),
                )
            ]
        )

    pool = await get_db_pool()

    async with pool.acquire() as conn:
        # First, resolve hook names to hook_ids
        hook_rows = await conn.fetch(
            """
            SELECT hook_id, name, hook_type
            FROM agents.hook_definitions
            WHERE name = ANY($1)
            AND is_active = true
            """,
            hook_names,
        )

        found_hooks = {row["name"]: row for row in hook_rows}
        not_found = [name for name in hook_names if name not in found_hooks]

        if not_found:
            return Err(f"Hook definitions not found: {', '.join(not_found)}")

        # Register each hook assignment (UPSERT)
        assignments = []
        for hook_name in hook_names:
            hook_row = found_hooks[hook_name]

            db_result = await conn.fetchrow(
                """
                INSERT INTO agents.hook_assignments (
                    hook_id,
                    agent_name,
                    session_id,
                    is_active,
                    priority,
                    config,
                    assigned_by,
                    expires_at
                ) VALUES ($1, $2, $3, true, $4, $5, $6, $7)
                ON CONFLICT (hook_id, agent_name, session_id)
                DO UPDATE SET
                    is_active = true,
                    priority = EXCLUDED.priority,
                    config = COALESCE(EXCLUDED.config, agents.hook_assignments.config),
                    assigned_by = COALESCE(EXCLUDED.assigned_by, agents.hook_assignments.assigned_by),
                    expires_at = EXCLUDED.expires_at,
                    assigned_at = NOW()
                RETURNING assignment_id
                """,
                hook_row["hook_id"],
                agent_name,
                session_id,
                priority,
                config,
                assigned_by,
                expires_at,
            )

            assignments.append(
                {
                    "assignment_id": str(db_result["assignment_id"]),
                    "hook_name": hook_name,
                    "hook_type": hook_row["hook_type"],
                }
            )

    # Format response
    result_lines = [
        f"Registered {len(assignments)} hook(s) for agent '{agent_name}':",
        "",
    ]

    for assignment in assignments:
        result_lines.append(f"  - {assignment['hook_name']} ({assignment['hook_type']})")
        result_lines.append(f"    assignment_id: {assignment['assignment_id']}")

    if session_id:
        result_lines.append(f"\nSession scope: {session_id}")
    else:
        result_lines.append("\nSession scope: all sessions")

    if expires_at:
        result_lines.append(f"Expires: {expires_at.isoformat()}")

    return Ok([TextContent(type="text", text="\n".join(result_lines))])


async def handle_register_hooks(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle register_hooks MCP tool call."""
    result = await _register_hooks_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(validation_error(result.error))


async def _unregister_hooks_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for unregister_hooks, returning a Result."""
    agent_name = arguments.get("agent_name")

    if not agent_name:
        return Err("agent_name is required")

    hook_names = arguments.get("hook_names")
    session_id = arguments.get("session_id")

    if not is_database_available():
        return Ok(
            [
                TextContent(
                    type="text",
                    text=f"Hook unregistration skipped (no DB): {agent_name}",
                )
            ]
        )

    pool = await get_db_pool()

    async with pool.acquire() as conn:
        if hook_names:
            # Unregister specific hooks
            if not isinstance(hook_names, list):
                hook_names = [hook_names]

            # Get hook_ids for the names
            hook_rows = await conn.fetch(
                """
                SELECT hook_id FROM agents.hook_definitions
                WHERE name = ANY($1)
                """,
                hook_names,
            )
            hook_ids = [row["hook_id"] for row in hook_rows]

            if session_id:
                db_result = await conn.execute(
                    """
                    UPDATE agents.hook_assignments
                    SET is_active = false
                    WHERE agent_name = $1
                    AND hook_id = ANY($2)
                    AND session_id = $3
                    """,
                    agent_name,
                    hook_ids,
                    session_id,
                )
            else:
                db_result = await conn.execute(
                    """
                    UPDATE agents.hook_assignments
                    SET is_active = false
                    WHERE agent_name = $1
                    AND hook_id = ANY($2)
                    """,
                    agent_name,
                    hook_ids,
                )
        else:
            # Unregister all hooks for agent
            if session_id:
                db_result = await conn.execute(
                    """
                    UPDATE agents.hook_assignments
                    SET is_active = false
                    WHERE agent_name = $1
                    AND session_id = $2
                    """,
                    agent_name,
                    session_id,
                )
            else:
                db_result = await conn.execute(
                    """
                    UPDATE agents.hook_assignments
                    SET is_active = false
                    WHERE agent_name = $1
                    """,
                    agent_name,
                )

        # Parse UPDATE result to get count
        count = int(db_result.split()[-1]) if db_result else 0

    result_lines = [
        f"Unregistered {count} hook assignment(s) for agent '{agent_name}'",
    ]

    if hook_names:
        result_lines.append(f"Hooks: {', '.join(hook_names)}")
    else:
        result_lines.append("Hooks: all")

    if session_id:
        result_lines.append(f"Session: {session_id}")

    return Ok([TextContent(type="text", text="\n".join(result_lines))])


async def handle_unregister_hooks(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle unregister_hooks MCP tool call."""
    result = await _unregister_hooks_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(required_field_error(result.error))


async def _get_agent_hooks_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for get_agent_hooks, returning a Result."""
    agent_name = arguments.get("agent_name")

    if not agent_name:
        return Err("agent_name is required")

    session_id = arguments.get("session_id")
    include_expired = arguments.get("include_expired", False)

    if not is_database_available():
        return Err("Database unavailable")

    pool = await get_db_pool()

    async with pool.acquire() as conn:
        base_query = """
            SELECT
                ha.assignment_id,
                ha.hook_id,
                hd.name as hook_name,
                hd.hook_type,
                hd.description,
                hd.matcher_pattern,
                ha.session_id,
                ha.is_active,
                ha.priority,
                ha.config,
                ha.assigned_at,
                ha.expires_at,
                ha.assigned_by
            FROM agents.hook_assignments ha
            JOIN agents.hook_definitions hd ON ha.hook_id = hd.hook_id
            WHERE ha.agent_name = $1
            AND ha.is_active = true
        """

        params = [agent_name]
        param_idx = 2

        if session_id:
            base_query += f" AND (ha.session_id = ${param_idx} OR ha.session_id IS NULL)"
            params.append(session_id)
            param_idx += 1

        if not include_expired:
            base_query += " AND (ha.expires_at IS NULL OR ha.expires_at > NOW())"

        base_query += " ORDER BY ha.priority, hd.execution_order, hd.name"

        rows = await conn.fetch(base_query, *params)

        if not rows:
            return Ok(
                [
                    TextContent(
                        type="text",
                        text=f"No active hook assignments for agent '{agent_name}'",
                    )
                ]
            )

        # Group by hook type
        hooks_by_type: dict[str, list] = {}
        for row in rows:
            hook_type = row["hook_type"]
            if hook_type not in hooks_by_type:
                hooks_by_type[hook_type] = []
            hooks_by_type[hook_type].append(row)

        result_lines = [
            f"# Hook Assignments for '{agent_name}'",
            "",
            f"Total: {len(rows)} active hook(s)",
            "",
        ]

        for hook_type, hooks in sorted(hooks_by_type.items()):
            result_lines.append(f"## {hook_type} ({len(hooks)})")
            result_lines.append("")

            for hook in hooks:
                scope = f"session={hook['session_id']}" if hook["session_id"] else "all sessions"
                result_lines.append(f"### {hook['hook_name']}")
                result_lines.append(f"- **Scope**: {scope}")
                result_lines.append(f"- **Priority**: {hook['priority']}")

                if hook["matcher_pattern"]:
                    result_lines.append(f"- **Matcher**: {hook['matcher_pattern']}")
                if hook["description"]:
                    result_lines.append(f"- **Description**: {hook['description']}")
                if hook["expires_at"]:
                    result_lines.append(f"- **Expires**: {hook['expires_at'].isoformat()}")
                if hook["config"]:
                    result_lines.append(f"- **Config**: {hook['config']}")

                result_lines.append("")

    return Ok([TextContent(type="text", text="\n".join(result_lines))])


async def handle_get_agent_hooks(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_agent_hooks MCP tool call."""
    result = await _get_agent_hooks_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(database_unavailable_error())


async def _list_hook_definitions_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for list_hook_definitions, returning a Result."""
    hook_type = arguments.get("hook_type")
    active_only = arguments.get("active_only", True)

    if not is_database_available():
        return Err("Database unavailable")

    pool = await get_db_pool()

    async with pool.acquire() as conn:
        query = """
            SELECT
                hook_id,
                name,
                hook_type,
                description,
                matcher_pattern,
                is_active,
                execution_order,
                filesystem_path
            FROM agents.hook_definitions
        """

        conditions = []
        params = []
        param_idx = 1

        if active_only:
            conditions.append("is_active = true")

        if hook_type:
            conditions.append(f"hook_type = ${param_idx}::agents.hook_type")
            params.append(hook_type)
            param_idx += 1

        if conditions:
            query += " WHERE " + " AND ".join(conditions)

        query += " ORDER BY hook_type, execution_order, name"

        rows = await conn.fetch(query, *params)

        if not rows:
            return Ok(
                [
                    TextContent(
                        type="text",
                        text="No hook definitions found",
                    )
                ]
            )

        # Group by hook type
        hooks_by_type: dict[str, list] = {}
        for row in rows:
            ht = row["hook_type"]
            if ht not in hooks_by_type:
                hooks_by_type[ht] = []
            hooks_by_type[ht].append(row)

        result_lines = [
            "# Available Hook Definitions",
            "",
            f"Total: {len(rows)} hook(s)",
            "",
        ]

        for ht, hooks in sorted(hooks_by_type.items()):
            result_lines.append(f"## {ht}")
            result_lines.append("")

            for hook in hooks:
                result_lines.append(f"- **{hook['name']}**")
                if hook["description"]:
                    result_lines.append(f"  {hook['description']}")
                if hook["matcher_pattern"]:
                    result_lines.append(f"  Matcher: `{hook['matcher_pattern']}`")
                result_lines.append("")

    return Ok([TextContent(type="text", text="\n".join(result_lines))])


async def handle_list_hook_definitions(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle list_hook_definitions MCP tool call."""
    result = await _list_hook_definitions_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(database_unavailable_error())
