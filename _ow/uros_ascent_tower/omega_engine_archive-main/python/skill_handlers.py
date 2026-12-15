"""
--- yaml
title: skill_handlers
file_name: skill_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import json
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..config import KERNEL_SKILLS_ROOT, REPO_ROOT
from ..errors import (
    ErrorCode,
    MCPError,
    error_response,
    internal_error,
    not_found_error,
)
from ..security import audit_scaffold
from ..skills import (
    list_skill_packages,
    log_scaffold_invocation,
    render_skill_template,
    scaffold_skill_files,
    skill_load_with_dimap,
)


def _skills_list_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for listing skills, returning a Result.

    Args:
        arguments: Tool arguments containing optional prefix filter.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        prefix = arguments.get("prefix")
        skills = list_skill_packages(prefix=prefix)

        if not skills:
            if prefix:
                return Ok(error_response(not_found_error("skill", prefix, suggestions=["Try without prefix filter"])))
            return Ok(error_response(not_found_error("skill", "anomalon_kernel/skills/", suggestions=["Check skill directory exists"])))

        result = {
            "count": len(skills),
            "prefix_filter": prefix,
            "skills": skills,
        }

        summary_lines = [f"Found {len(skills)} skill packages:\n"]
        for skill in skills:
            templates_info = f" [{skill['template_count']} templates]" if skill["has_templates"] else ""
            examples_info = f" [{skill['example_count']} examples]" if skill["has_examples"] else ""
            summary_lines.append(f"- **{skill['slug']}**: {skill['description'][:60]}...{templates_info}{examples_info}")

        return Ok([
            TextContent(type="text", text="\n".join(summary_lines)),
            TextContent(type="text", text=f"\n```json\n{json.dumps(result, indent=2)}\n```"),
        ])
    except Exception as e:
        return Err(f"Error listing skills: {e}")


async def handle_skills_list(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle skills_list tool call."""
    result = _skills_list_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _skills_get_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting a skill, returning a Result.

    Args:
        arguments: Tool arguments containing slug or name.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        slug = arguments.get("slug") or arguments.get("skill_slug") or arguments.get("name")
        if not slug:
            return Ok([TextContent(type="text", text="Error: slug or name parameter is required")])
        skill = skill_load_with_dimap(arguments)

        if skill is None:
            all_skills = list_skill_packages()
            similar = [s["slug"] for s in all_skills if slug.lower() in s["slug"].lower()][:5]
            return Ok(error_response(not_found_error("skill", slug, suggestions=similar)))

        if "error" in skill:
            return Ok(error_response(internal_error(f"Error reading skill: {skill['error']}")))

        output_lines = [
            f"# Skill: {skill['name']}",
            f"**Slug**: {skill['slug']}",
            f"**Description**: {skill['description']}",
            f"**Allowed Tools**: {', '.join(skill['allowed_tools']) if skill['allowed_tools'] else 'All'}",
            f"**Path**: {skill['path']}",
        ]

        if skill["templates"]:
            output_lines.append(f"\n## Templates ({len(skill['templates'])})")
            for t in skill["templates"]:
                jinja_badge = " (Jinja2)" if t["is_jinja2"] else ""
                output_lines.append(f"- {t['name']}{jinja_badge}")

        if skill["examples"]:
            output_lines.append(f"\n## Examples ({len(skill['examples'])})")
            for e in skill["examples"]:
                output_lines.append(f"- {e['name']}")

        output_lines.append("\n## SKILL.md Content")
        output_lines.append("```markdown")
        output_lines.append(skill["skill_md_content"])
        output_lines.append("```")

        return Ok([TextContent(type="text", text="\n".join(output_lines))])
    except Exception as e:
        return Err(f"Error getting skill: {e}")


async def handle_skills_get(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle skills_get tool call.

    Accepts slug or name parameter (matches sdlc.agents.skills.slug / .name).
    """
    result = _skills_get_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


# Module-level dispatcher instance (cached scan at first use)
_skill_dispatcher: Any = None


def _get_dispatcher() -> Any:
    """Lazy singleton SkillDispatcher over kernel skills (Cohen Enactment)."""
    global _skill_dispatcher
    if _skill_dispatcher is None:
        from anomalon_kernel.application.services.analytic.dispatcher import SkillDispatcher

        _skill_dispatcher = SkillDispatcher(skills_root=KERNEL_SKILLS_ROOT)
    return _skill_dispatcher


def _get_skill_context_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting skill context, returning a Result.

    Args:
        arguments: Tool arguments containing query string.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        query = arguments.get("query", "").strip()
        if not query:
            return Ok([TextContent(type="text", text="Error: query parameter is required")])

        try:
            dispatcher = _get_dispatcher()
            content = dispatcher.get_skill_context(query)
        except Exception as e:
            return Ok(error_response(
                MCPError(
                    code=ErrorCode.INTERNAL_ERROR,
                    message=f"Skill context lookup failed: {e}",
                    details={"query": query},
                )
            ))

        if not content:
            return Ok([
                TextContent(
                    type="text",
                    text=f"No skill matched query '{query}'. Try another keyword (e.g. agent name, 'lambda 152', 'geometry').",
                )
            ])

        return Ok([TextContent(type="text", text=content)])
    except Exception as e:
        return Err(f"Error getting skill context: {e}")


async def handle_get_skill_context(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_skill_context tool call.

    Returns raw markdown from kernel skills (SKILL_ROOTS_ORDERED) for the given
    query (keyword match on filenames). For use by the orchestrator when activating
    an agent -- inject the returned text as system prefix. Uses SkillDispatcher.
    """
    result = _get_skill_context_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _skills_render_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for rendering a skill template, returning a Result.

    Args:
        arguments: Tool arguments containing slug, template_name, and optional params.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        slug = arguments.get("slug") or arguments.get("skill_slug") or arguments.get("name")
        if not slug:
            return Ok([TextContent(type="text", text="Error: slug or name parameter is required")])
        template_name = arguments["template_name"]
        params = arguments.get("params", {})

        result = render_skill_template(
            slug=slug,
            template_name=template_name,
            params=params,
            sandboxed=True,
        )

        if not result["success"]:
            error = MCPError(
                code=ErrorCode.NOT_FOUND_TEMPLATE,
                message=f"Failed to render template: {result['error']}",
                details={"skill": slug, "template": template_name},
                suggestions=result.get("available_templates", []),
            )
            return Ok(error_response(error))

        summary = (
            f"Rendered template successfully\n"
            f"  Skill: {result['slug']}\n"
            f"  Template: {result['template_name']}\n"
            f"  Params: {json.dumps(result['params'])}\n"
            f"  Output length: {result['rendered_length']} chars\n"
        )

        return Ok([
            TextContent(type="text", text=summary),
            TextContent(type="text", text=f"```\n{result['rendered']}\n```"),
        ])
    except Exception as e:
        return Err(f"Error rendering skill template: {e}")


async def handle_skills_render(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle skills_render tool call.

    Accepts slug or name parameter (matches sdlc.agents.skills.slug / .name).
    """
    result = _skills_render_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _skills_scaffold_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for scaffolding skill files, returning a Result.

    Args:
        arguments: Tool arguments containing slug, templates, params, dry_run, overwrite.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        slug = arguments.get("slug") or arguments.get("skill_slug") or arguments.get("name")
        if not slug:
            return Ok([TextContent(type="text", text="Error: slug or name parameter is required")])
        templates = arguments["templates"]
        params = arguments.get("params", {})
        dry_run = arguments.get("dry_run", True)
        overwrite = arguments.get("overwrite", False)
        agent_name = arguments.get("agent_name") or arguments.get("agent_slug")  # backward compat

        result = scaffold_skill_files(
            slug=slug,
            templates=templates,
            params=params,
            dry_run=dry_run,
            overwrite=overwrite,
        )

        # Auto-log invocation
        files_written = []
        if not result.get("dry_run", True):
            files_written = [f["relative_path"] for f in result.get("written_files", [])]

        log_scaffold_invocation(
            slug=slug,
            templates=templates,
            dry_run=result.get("dry_run", True),
            success=result["success"],
            files_written=files_written,
            agent_name=agent_name,
        )

        # STORY-021-005: Security audit logging for scaffold operations
        audit_scaffold(
            slug=slug,
            templates=templates,
            dry_run=result.get("dry_run", True),
            success=result["success"],
            files_written=files_written if files_written else None,
            error=result.get("error"),
            caller=agent_name or "unknown",
        )

        if not result["success"]:
            error = MCPError(
                code=ErrorCode.INTERNAL_ERROR,
                message=f"Scaffold failed: {result.get('error', 'Unknown error')}",
                details={"skill": slug},
            )
            if result.get("validation_errors"):
                error.details["validation_errors"] = [
                    {"template": err["template"], "error": err["error"]} for err in result["validation_errors"]
                ]
            return Ok(error_response(error))

        # Build response
        is_dry_run = result.get("dry_run", True)
        mode = "DRY RUN PREVIEW" if is_dry_run else "SCAFFOLDED"
        file_count = result.get("total_planned", 0) if is_dry_run else result.get("total_written", 0)

        lines = [
            f"{'[DRY RUN]' if is_dry_run else '[WRITTEN]'} {mode}: {file_count} file(s)",
            f"  Skill: {result.get('slug', slug)}",
            f"  Params: {json.dumps(params)}",
            "",
        ]

        if is_dry_run:
            for item in result.get("planned_writes", []):
                lines.append(f"+ {item['relative_path']}")
                lines.append(f"   Template: {item['template_name']}")
                lines.append(f"   Length: {item['content_length']} chars")
                if item.get("preview"):
                    lines.append(f"   Preview: {item['preview']}")
                lines.append("")

            for err in result.get("validation_errors", []):
                lines.append(f"x {err.get('output_path', err['template'])}")
                lines.append(f"   Error: {err['error']}")
                lines.append("")
        else:
            for item in result.get("written_files", []):
                lines.append(f"+ {item['relative_path']}")
                lines.append(f"   Template: {item['template_name']}")
                lines.append(f"   Length: {item['content_length']} chars")
                lines.append("")

            for err in result.get("write_errors", []):
                lines.append(f"x {err['output_path']}")
                lines.append(f"   Error: {err['error']}")
                lines.append("")

            lines.append(f"Files written to: {REPO_ROOT}")

        return Ok([TextContent(type="text", text="\n".join(lines))])
    except Exception as e:
        return Err(f"Error scaffolding skill files: {e}")


async def handle_skills_scaffold(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle skills_scaffold tool call.

    Accepts slug or name parameter (matches sdlc.agents.skills.slug / .name).
    """
    result = _skills_scaffold_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


# =========================================================================
# Sprint 048 - Skill Invocation Tracking Handlers
# =========================================================================


async def _get_skill_invocations_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting skill invocations, returning a Result.

    Args:
        arguments: Tool arguments containing optional skill_id, agent_code,
                   sprint_id, and limit filters.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from ..database import get_db_pool, is_database_available
    from ..errors import database_unavailable_error

    try:
        if not is_database_available():
            return Ok(error_response(database_unavailable_error()))

        skill_id = arguments.get("skill_id")
        agent_code = arguments.get("agent_code")
        sprint_id = arguments.get("sprint_id")
        limit = arguments.get("limit", 50)

        pool = await get_db_pool()

        async with pool.acquire() as conn:
            query = """
                SELECT
                    invocation_id,
                    skill_id,
                    agent_code,
                    sprint_id,
                    success,
                    duration_ms,
                    invoked_at
                FROM agents.skill_invocations
                WHERE 1=1
            """
            params = []
            param_idx = 1

            if skill_id:
                query += f" AND skill_id = ${param_idx}"
                params.append(skill_id)
                param_idx += 1

            if agent_code:
                query += f" AND agent_code = ${param_idx}"
                params.append(agent_code)
                param_idx += 1

            if sprint_id:
                query += f" AND sprint_id = ${param_idx}"
                params.append(sprint_id)
                param_idx += 1

            query += f" ORDER BY invoked_at DESC LIMIT ${param_idx}"
            params.append(limit)

            rows = await conn.fetch(query, *params)

            if not rows:
                filters = []
                if skill_id:
                    filters.append(f"skill={skill_id}")
                if agent_code:
                    filters.append(f"agent={agent_code}")
                if sprint_id:
                    filters.append(f"sprint={sprint_id}")
                filter_str = ", ".join(filters) if filters else "none"
                return Ok([
                    TextContent(
                        type="text",
                        text=f"No skill invocations found (filters: {filter_str})",
                    )
                ])

            # Format results
            lines = [
                f"# Skill Invocations ({len(rows)} results)",
                "",
            ]

            for row in rows:
                status = "\u2713" if row["success"] else "\u2717"
                duration = f" ({row['duration_ms']}ms)" if row["duration_ms"] else ""
                sprint = f" [Sprint {row['sprint_id']}]" if row["sprint_id"] else ""
                lines.append(
                    f"{status} {row['skill_id']} by {row['agent_code'] or 'unknown'}"
                    f"{duration}{sprint} @ {row['invoked_at'].isoformat()}"
                )

            return Ok([TextContent(type="text", text="\n".join(lines))])
    except Exception as e:
        return Err(f"Error getting skill invocations: {e}")


async def handle_get_skill_invocations(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_skill_invocations tool call.

    Sprint 048 - STORY-048-001: Query skill invocation history.
    """
    result = await _get_skill_invocations_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _get_skill_stats_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting skill statistics, returning a Result.

    Args:
        arguments: Tool arguments containing optional skill_ids and sprint_id filters.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from ..database import get_db_pool, is_database_available
    from ..errors import database_unavailable_error

    try:
        if not is_database_available():
            return Ok(error_response(database_unavailable_error()))

        skill_ids = arguments.get("skill_ids", [])
        sprint_id = arguments.get("sprint_id")

        pool = await get_db_pool()

        async with pool.acquire() as conn:
            # Build query for skills table stats
            skills_query = """
                SELECT
                    slug,
                    times_invoked,
                    last_used_at
                FROM agents.skills
            """

            if skill_ids:
                skills_query += " WHERE slug = ANY($1)"
                skills_rows = await conn.fetch(skills_query, skill_ids)
            else:
                skills_rows = await conn.fetch(skills_query)

            # Get sprint-specific stats if requested
            sprint_stats = {}
            if sprint_id:
                sprint_query = """
                    SELECT
                        skill_id,
                        COUNT(*) as count,
                        SUM(CASE WHEN success THEN 1 ELSE 0 END) as success_count
                    FROM agents.skill_invocations
                    WHERE sprint_id = $1
                    GROUP BY skill_id
                """
                sprint_rows = await conn.fetch(sprint_query, sprint_id)
                for row in sprint_rows:
                    sprint_stats[row["skill_id"]] = {
                        "count": row["count"],
                        "success_rate": (row["success_count"] / row["count"] * 100 if row["count"] > 0 else 0),
                    }

            if not skills_rows:
                return Ok([
                    TextContent(
                        type="text",
                        text="No skill statistics found",
                    )
                ])

            # Format results
            lines = [
                f"# Skill Statistics ({len(skills_rows)} skills)",
                "",
            ]

            if sprint_id:
                lines.append(f"Sprint {sprint_id} filter applied\n")

            for row in skills_rows:
                slug = row["slug"]
                total = row["times_invoked"] or 0
                last = row["last_used_at"].isoformat() if row["last_used_at"] else "never"

                lines.append(f"## {slug}")
                lines.append(f"- Total invocations: {total}")
                lines.append(f"- Last used: {last}")

                if slug in sprint_stats:
                    s = sprint_stats[slug]
                    lines.append(f"- Sprint {sprint_id}: {s['count']} calls ({s['success_rate']:.0f}% success)")

                lines.append("")

            return Ok([TextContent(type="text", text="\n".join(lines))])
    except Exception as e:
        return Err(f"Error getting skill statistics: {e}")


async def handle_get_skill_stats(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_skill_stats tool call.

    Sprint 048 - STORY-048-001: Get usage statistics for skills.
    """
    result = await _get_skill_stats_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))
