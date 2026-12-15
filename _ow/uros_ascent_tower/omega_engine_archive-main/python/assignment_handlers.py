"""
--- yaml
title: assignment_handlers
file_name: assignment_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Skill assignment tool handlers.

Handles: assign_skill_to_agent, remove_skill_from_agent, bulk_assign_skills,
         update_skill_proficiency, record_skill_invocation

STORY-021-002: Updated to use standardized error responses.
STORY-021-003: Refactored to use database context managers.
STORY-021-008: Added TypedDict type hints for query results.
"""

from typing import Any

import yaml  # type: ignore[import-untyped]
from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..config import VALID_PROFICIENCIES
from ..database import (
    db_transaction,
    get_agent_id,
    is_database_available,
    skill_exists,
)
from ..errors import (
    ErrorCode,
    MCPError,
    error_response,
    from_legacy_dict,
)
from ..types import InvocationStatsResult, IsInsertResult, ProficiencyResult


def _assign_skill_to_agent(
    agent_name: str,
    skill_id: str,
    proficiency: str = "basic",
    sprint_id: str | None = None,
    assigned_by: str | None = None,
    notes: str | None = None,
) -> Result[dict, str]:
    """Assign a skill to an agent via UPSERT.

    STORY-021-003: Refactored to use db_transaction() context manager.
    """
    if not is_database_available():
        return Err("Database not available")

    if proficiency not in VALID_PROFICIENCIES:
        return Err(f"Invalid proficiency: {proficiency}")

    try:
        with db_transaction() as conn:
            agent_id = get_agent_id(conn, agent_name)
            if not agent_id:
                return Err(f"Agent not found: {agent_name}")

            if not skill_exists(conn, skill_id):
                return Err(f"Skill not found: {skill_id}")

            with conn.cursor() as cur:
                cur.execute(
                    """
                    INSERT INTO agents.skills (
                        agent_id, skill_id, proficiency, sprint_id, assigned_by, notes, assigned_at
                    ) VALUES (
                        %s, %s, %s, %s, %s, %s, NOW()
                    )
                    ON CONFLICT (agent_id, skill_id) DO UPDATE SET
                        proficiency = EXCLUDED.proficiency,
                        sprint_id = COALESCE(EXCLUDED.sprint_id, agents.skills.sprint_id),
                        assigned_by = COALESCE(EXCLUDED.assigned_by, agents.skills.assigned_by),
                        notes = COALESCE(EXCLUDED.notes, agents.skills.notes)
                    RETURNING (xmax = 0) AS is_insert
                    """,
                    (agent_id, skill_id, proficiency, sprint_id, assigned_by, notes),
                )
                # STORY-021-008: Type hint for RETURNING clause result
                result: IsInsertResult | None = cur.fetchone()  # type: ignore[assignment]
                is_new = result[0] if result else False

            return Ok(
                {
                    "success": True,
                    "action": "inserted" if is_new else "updated",
                    "agent_name": agent_name,
                    "skill_id": skill_id,
                    "proficiency": proficiency,
                    "sprint_id": sprint_id,
                }
            )

    except Exception as e:
        return Err(str(e))


def _remove_skill_from_agent(agent_name: str, skill_id: str) -> Result[dict, str]:
    """Remove a skill assignment from an agent.

    STORY-021-003: Refactored to use db_transaction() context manager.
    """
    if not is_database_available():
        return Err("Database not available")

    try:
        with db_transaction() as conn:
            agent_id = get_agent_id(conn, agent_name)
            if not agent_id:
                return Err(f"Agent not found: {agent_name}")

            with conn.cursor() as cur:
                cur.execute(
                    "DELETE FROM agents.skills WHERE agent_id = %s AND skill_id = %s",
                    (agent_id, skill_id),
                )
                deleted = cur.rowcount

            if deleted == 0:
                return Err(f"Skill assignment not found: {agent_name} <- {skill_id}")

            return Ok(
                {
                    "success": True,
                    "action": "removed",
                    "agent_name": agent_name,
                    "skill_id": skill_id,
                }
            )

    except Exception as e:
        return Err(str(e))


def _bulk_assign_skills(yaml_content: str, dry_run: bool = False) -> Result[dict, str]:
    """Bulk assign skills from YAML content string."""
    try:
        config = yaml.safe_load(yaml_content)
    except Exception:
        return Err("Failed to parse YAML: invalid syntax")

    if not config:
        return Err("Empty YAML content")

    sprint_id = config.get("sprint_id")
    assigned_by = config.get("assigned_by", "bulk_assign_mcp")
    assignments = config.get("assignments", [])

    if not assignments:
        return Err("No assignments found in YAML")

    results = {
        "success": True,
        "dry_run": dry_run,
        "sprint_id": sprint_id,
        "processed": 0,
        "inserted": 0,
        "updated": 0,
        "errors": [],
    }

    for assignment in assignments:
        agent_name = assignment.get("agent")
        skills = assignment.get("skills", [])

        for skill_config in skills:
            skill_id = skill_config.get("skill_id")
            proficiency = skill_config.get("proficiency", "basic")
            notes = skill_config.get("notes")

            if dry_run:
                if not is_database_available():
                    results["errors"].append({"agent": agent_name, "skill": skill_id, "error": "Database unavailable"})
                else:
                    results["processed"] += 1
                continue

            assign_result = _assign_skill_to_agent(
                agent_name=agent_name,
                skill_id=skill_id,
                proficiency=proficiency,
                sprint_id=sprint_id,
                assigned_by=assigned_by,
                notes=notes,
            )

            results["processed"] += 1

            if isinstance(assign_result, Ok):
                if assign_result.value.get("action") == "inserted":
                    results["inserted"] += 1
                elif assign_result.value.get("action") == "updated":
                    results["updated"] += 1
            else:
                results["errors"].append({"agent": agent_name, "skill": skill_id, "error": assign_result.error})

    if results["errors"]:
        results["success"] = False

    return Ok(results)


def _update_skill_proficiency(agent_name: str, skill_id: str, new_proficiency: str) -> Result[dict, str]:
    """Update the proficiency level for an existing skill assignment.

    STORY-021-003: Refactored to use db_transaction() context manager.
    """
    if not is_database_available():
        return Err("Database not available")

    if new_proficiency not in VALID_PROFICIENCIES:
        return Err(f"Invalid proficiency: {new_proficiency}")

    try:
        with db_transaction() as conn:
            agent_id = get_agent_id(conn, agent_name)
            if not agent_id:
                return Err(f"Agent not found: {agent_name}")

            with conn.cursor() as cur:
                cur.execute(
                    "SELECT proficiency FROM agents.skills WHERE agent_id = %s AND skill_id = %s",
                    (agent_id, skill_id),
                )
                # STORY-021-008: Type hint for proficiency lookup result
                row: ProficiencyResult | None = cur.fetchone()  # type: ignore[assignment]
                if not row:
                    return Err(f"Skill assignment not found: {agent_name} <- {skill_id}")

                previous_proficiency = row[0]

                cur.execute(
                    "UPDATE agents.skills SET proficiency = %s WHERE agent_id = %s AND skill_id = %s",
                    (new_proficiency, agent_id, skill_id),
                )

            return Ok(
                {
                    "success": True,
                    "agent_name": agent_name,
                    "skill_id": skill_id,
                    "previous_proficiency": previous_proficiency,
                    "new_proficiency": new_proficiency,
                }
            )

    except Exception as e:
        return Err(str(e))


def _record_skill_invocation(agent_name: str, skill_id: str, success: bool = True) -> Result[dict, str]:
    """Record a skill invocation for an agent.

    STORY-021-003: Refactored to use db_transaction() context manager.
    """
    if not is_database_available():
        return Err("Database not available")

    try:
        with db_transaction() as conn:
            agent_id = get_agent_id(conn, agent_name)
            if not agent_id:
                return Err(f"Agent not found: {agent_name}")

            with conn.cursor() as cur:
                cur.execute(
                    "SELECT times_invoked, success_rate FROM agents.skills WHERE agent_id = %s AND skill_id = %s",
                    (agent_id, skill_id),
                )
                # STORY-021-008: Type hint for invocation stats result
                row: InvocationStatsResult | None = cur.fetchone()  # type: ignore[assignment]

                if not row:
                    # Skill assignment doesn't exist - create it
                    if not skill_exists(conn, skill_id):
                        return Err(f"Skill not found: {skill_id}")

                    initial_rate = 100.0 if success else 0.0
                    cur.execute(
                        """
                        INSERT INTO agents.skills (
                            agent_id, skill_id, proficiency, times_invoked,
                            success_rate, last_used_at, assigned_at
                        )
                        VALUES (%s, %s, 'basic', 1, %s, NOW(), NOW())
                        """,
                        (agent_id, skill_id, initial_rate),
                    )

                    return Ok(
                        {
                            "success": True,
                            "action": "created_and_invoked",
                            "agent_name": agent_name,
                            "skill_id": skill_id,
                            "times_invoked": 1,
                            "success_rate": initial_rate,
                            "proficiency": "basic",
                        }
                    )

                # Update existing skill assignment
                current_count = row[0] or 0
                current_rate = row[1] or 0.0

                new_count = current_count + 1
                success_value = 100.0 if success else 0.0
                new_rate = (current_rate * current_count + success_value) / new_count

                cur.execute(
                    """
                    UPDATE agents.skills
                    SET times_invoked = %s, success_rate = %s, last_used_at = NOW()
                    WHERE agent_id = %s AND skill_id = %s
                    """,
                    (new_count, new_rate, agent_id, skill_id),
                )

                return Ok(
                    {
                        "success": True,
                        "action": "invoked",
                        "agent_name": agent_name,
                        "skill_id": skill_id,
                        "times_invoked": new_count,
                        "success_rate": round(new_rate, 2),
                    }
                )

    except Exception as e:
        return Err(str(e))


async def handle_assign_skill_to_agent(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle assign_skill_to_agent tool call.

    Sprint 030: Renamed agent_slug -> agent_name (matches DB column).
    Sprint 031: Added type guard for mypy compliance.
    """
    agent_name = arguments.get("agent_name") or arguments.get("agent_slug")  # backward compat
    if not agent_name:
        return [TextContent(type="text", text="Error: agent_name is required")]
    assert isinstance(agent_name, str)  # Type narrowing for mypy
    result = _assign_skill_to_agent(
        agent_name=agent_name,
        skill_id=arguments["skill_id"],
        proficiency=arguments.get("proficiency", "basic"),
        sprint_id=arguments.get("sprint_id"),
        assigned_by=arguments.get("assigned_by"),
        notes=arguments.get("notes"),
    )

    if isinstance(result, Ok):
        data = result.value
        return [
            TextContent(
                type="text",
                text=(
                    f"Skill {data['action']}: {data['agent_name']} <- "
                    f"{data['skill_id']} ({data['proficiency']})"
                    + (f"\n  Sprint: {data['sprint_id']}" if data.get("sprint_id") else "")
                ),
            )
        ]
    else:
        return error_response(
            from_legacy_dict({"success": False, "error": result.error})
            or MCPError(code=ErrorCode.INTERNAL_ERROR, message=result.error)
        )


async def handle_remove_skill_from_agent(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle remove_skill_from_agent tool call.

    Sprint 030: Renamed agent_slug -> agent_name (matches DB column).
    Sprint 031: Added type guard for mypy compliance.
    """
    agent_name = arguments.get("agent_name") or arguments.get("agent_slug")  # backward compat
    if not agent_name:
        return [TextContent(type="text", text="Error: agent_name is required")]
    assert isinstance(agent_name, str)  # Type narrowing for mypy
    result = _remove_skill_from_agent(
        agent_name=agent_name,
        skill_id=arguments["skill_id"],
    )

    if isinstance(result, Ok):
        data = result.value
        return [
            TextContent(
                type="text",
                text=f"Skill removed: {data['agent_name']} <- {data['skill_id']}",
            )
        ]
    else:
        return [TextContent(type="text", text=f"Failed to remove skill: {result.error}")]


async def handle_bulk_assign_skills(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle bulk_assign_skills tool call.

    Sprint 108: Accept yaml_content OR assignments parameter.
    """
    yaml_content = arguments.get("yaml_content") or arguments.get("assignments")
    if not yaml_content:
        return [TextContent(type="text", text="Error: yaml_content or assignments parameter is required")]

    # If assignments is a dict/list, convert to YAML string
    if not isinstance(yaml_content, str):
        yaml_content = yaml.dump(yaml_content)

    result = _bulk_assign_skills(
        yaml_content=yaml_content,
        dry_run=arguments.get("dry_run", False),
    )

    if isinstance(result, Err):
        return error_response(
            MCPError(
                code=ErrorCode.VALIDATION_INVALID_YAML if "parse" in result.error.lower() else ErrorCode.INTERNAL_ERROR,
                message=f"Bulk assignment failed: {result.error}",
            )
        )

    data = result.value
    if data["success"]:
        return [
            TextContent(
                type="text",
                text=(
                    f"Bulk assignment complete{' (dry run)' if data.get('dry_run') else ''}\n"
                    f"  Sprint: {data.get('sprint_id', 'N/A')}\n"
                    f"  Processed: {data['processed']}\n"
                    f"  Inserted: {data['inserted']}\n"
                    f"  Updated: {data['updated']}"
                ),
            )
        ]
    else:
        error = MCPError(
            code=ErrorCode.INTERNAL_ERROR,
            message="Bulk assignment had errors",
            details={
                "processed": data.get("processed", 0),
                "errors": data.get("errors", [])[:5],
            },
        )
        return error_response(error)


async def handle_update_skill_proficiency(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle update_skill_proficiency tool call.

    Sprint 030: Renamed agent_slug -> agent_name (matches DB column).
    Sprint 031: Added type guard for mypy compliance.
    """
    agent_name = arguments.get("agent_name") or arguments.get("agent_slug")  # backward compat
    if not agent_name:
        return [TextContent(type="text", text="Error: agent_name is required")]
    assert isinstance(agent_name, str)  # Type narrowing for mypy

    # Sprint 108: Accept new_proficiency OR proficiency parameter
    new_proficiency = arguments.get("new_proficiency") or arguments.get("proficiency")
    if not new_proficiency:
        return [TextContent(type="text", text="Error: new_proficiency or proficiency parameter is required")]

    result = _update_skill_proficiency(
        agent_name=agent_name,
        skill_id=arguments.get("skill_id", ""),
        new_proficiency=new_proficiency,
    )

    if isinstance(result, Ok):
        data = result.value
        return [
            TextContent(
                type="text",
                text=(
                    f"Proficiency updated: {data['agent_name']} <- {data['skill_id']}\n"
                    f"  Previous: {data['previous_proficiency']}\n"
                    f"  New: {data['new_proficiency']}"
                ),
            )
        ]
    else:
        return [TextContent(type="text", text=f"Failed to update proficiency: {result.error}")]


async def handle_record_skill_invocation(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle record_skill_invocation tool call.

    Sprint 030: Renamed agent_slug -> agent_name (matches DB column).
    Sprint 031: Added type guard for mypy compliance.
    """
    agent_name = arguments.get("agent_name") or arguments.get("agent_slug")  # backward compat
    if not agent_name:
        return [TextContent(type="text", text="Error: agent_name is required")]
    assert isinstance(agent_name, str)  # Type narrowing for mypy
    result = _record_skill_invocation(
        agent_name=agent_name,
        skill_id=arguments["skill_id"],
        success=arguments.get("success", True),
    )

    if isinstance(result, Ok):
        data = result.value
        action_desc = (
            "Created assignment and recorded invocation"
            if data.get("action") == "created_and_invoked"
            else "Recorded invocation"
        )
        return [
            TextContent(
                type="text",
                text=(
                    f"{action_desc}: {data['agent_name']} <- {data['skill_id']}\n"
                    f"  Times invoked: {data['times_invoked']}\n"
                    f"  Success rate: {data['success_rate']}%"
                ),
            )
        ]
    else:
        return [TextContent(type="text", text=f"Failed to record invocation: {result.error}")]
