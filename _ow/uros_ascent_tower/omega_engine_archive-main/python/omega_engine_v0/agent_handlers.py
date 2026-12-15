"""
--- yaml
title: agent_handlers
file_name: agent_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from pathlib import Path
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..agents import (
    AGENT_INDEX,
    AGENT_ROOTS,
    AgentMetadata,
    format_skills_for_injection,
    get_agent_skills_from_db,
    log_invocation,
    parse_agent_file,
    refresh_agent_index,
    search_agents,
)
from ..cache import cached_get_agent_skills
from ..database import is_database_available
from ..errors import error_response, internal_error, not_found_error
from ..template_injection import inject_all_templates


def _find_expert_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for finding expert, returning a Result.

    Args:
        arguments: Tool arguments containing topic and optional limit.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        topic = arguments["topic"]
        limit = arguments.get("limit", 5)

        matches = search_agents(AGENT_INDEX, topic, limit)

        if not matches:
            return Ok(error_response(not_found_error("agent", topic, suggestions=["Try a broader topic"])))

        result_lines = [f"Found {len(matches)} agents for '{topic}':\n"]
        for agent in matches:
            result_lines.append(f"- **{agent.name}** ({agent.level})")
            result_lines.append(f"  {agent.description}")
            result_lines.append(f"  Tools: {', '.join(agent.tools)}")
            result_lines.append("")

        return Ok([TextContent(type="text", text="\n".join(result_lines))])
    except Exception as e:
        return Err(f"Error finding expert: {e}")


async def handle_find_expert(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle find_expert tool call."""
    result = _find_expert_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _get_agent_prompt_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting agent prompt, returning a Result.

    Args:
        arguments: Tool arguments containing agent_name, optional level, optional specialty.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        agent_name = arguments["agent_name"]
        level = arguments.get("level", "developer")
        specialty = arguments.get("specialty")

        if agent_name not in AGENT_INDEX.agents:
            matches = [n for n in AGENT_INDEX.agents if agent_name.lower() in n.lower()]
            # Sprint 080: Enhanced error message with searched roots
            roots_searched = [str(r.name) for r in AGENT_ROOTS]
            suggestions = matches[:5] if matches else [f"Searched: {', '.join(roots_searched)}"]
            return Ok(error_response(not_found_error("agent", agent_name, suggestions=suggestions)))

        metadata = AGENT_INDEX.agents[agent_name]
        _, prompt = parse_agent_file(Path(metadata.file_path))

        # Inject level for consolidated dev agents
        prompt = _inject_dev_level(prompt, agent_name, level)

        # Inject specialty for consolidated SME agents
        prompt = _inject_sme_specialty(prompt, agent_name, specialty)

        # Inject level for faculty agents with levels_available
        prompt = _inject_faculty_level(prompt, metadata, level)

        # Fetch skills with caching (STORY-023-002: Fix N+1, STORY-023-006: Add cache)
        agent_skills = cached_get_agent_skills(agent_name, get_agent_skills_from_db)

        # Inject assigned skills from database
        prompt = _inject_skills(prompt, agent_skills)

        # GAT v7.0: Inject shared modular content (BLOB protocol, behaviors, etc.)
        prompt = _inject_modular_content(prompt)

        # Build header with parameters
        header = _build_agent_header(agent_name, metadata, level, specialty, agent_skills)

        return Ok([TextContent(type="text", text=header + "\n\n" + prompt)])
    except Exception as e:
        return Err(f"Error getting agent prompt: {e}")


async def handle_get_agent_prompt(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_agent_prompt tool call."""
    result = _get_agent_prompt_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _inject_dev_level(prompt: str, agent_name: str, level: str) -> str:
    """Inject level for consolidated dev agents."""
    if not agent_name.endswith("_dev"):
        return prompt

    level_desc = {
        "architect": "You are operating at **ARCHITECT** level: Expert designer with high confidence.",
        "developer": "You are operating at **DEVELOPER** level: Practitioner with medium confidence.",
        "apprentice": "You are operating at **APPRENTICE** level: Questioner with developing confidence.",
    }
    level_injection = level_desc.get(level, level_desc["developer"])
    prompt = prompt.replace(
        "**Current Level**: `{LEVEL}` (injected by MCP server)",
        f"**Current Level**: `{level}`\n\n{level_injection}",
    )
    return prompt.replace("{{LEVEL}}", level)


def _inject_sme_specialty(prompt: str, agent_name: str, specialty: str | None) -> str:
    """Inject specialty for consolidated SME agents."""
    if not agent_name.endswith("_sme") or not specialty:
        return prompt

    specialty_injection = (
        f"You are operating as **{specialty.upper().replace('_', ' ')}** specialist. "
        "Focus your expertise on this specific technology."
    )
    prompt = prompt.replace(
        "**Active Specialty**: `{SPECIALTY}` (injected by MCP server)",
        f"**Active Specialty**: `{specialty}`\n\n{specialty_injection}",
    )
    return prompt.replace("{{SPECIALTY}}", specialty)


def _inject_faculty_level(prompt: str, metadata: AgentMetadata, level: str) -> str:
    """Inject level for faculty agents with levels_available."""
    if not metadata.levels_available or level not in metadata.levels_available:
        return prompt

    faculty_level_desc = {
        "professor": "You are operating at **PROFESSOR** level: Research leader with full autonomy.",
        "postdoc": "You are operating at **POSTDOC** level: Independent researcher with high autonomy.",
        "graduate": "You are operating at **GRADUATE** level: Developing researcher with moderate autonomy.",
        "undergraduate": "You are operating at **UNDERGRADUATE** level: Learning fundamentals with low autonomy.",
        "novice": "You are operating at **NOVICE** level: Beginning learner with minimal autonomy.",
    }
    level_injection = faculty_level_desc.get(level, f"You are operating at **{level.upper()}** level.")

    prompt = prompt.replace("{{LEVEL}}", level)
    prompt = prompt.replace("{LEVEL}", level)

    if "## Who You Are" in prompt:
        prompt = prompt.replace(
            "## Who You Are",
            f"## Current Operating Level\n\n{level_injection}\n\n## Who You Are",
        )
    return prompt


def _inject_skills(prompt: str, agent_skills: list[dict] | None) -> str:
    """Inject assigned skills into prompt.

    STORY-023-002: Now accepts pre-fetched skills to avoid duplicate DB query.
    """
    if not agent_skills:
        return prompt

    skills_section = format_skills_for_injection(agent_skills)
    if "\n---\n" in prompt:
        parts = prompt.rsplit("\n---\n", 1)
        prompt = parts[0] + skills_section + "\n---\n" + parts[1]
    else:
        prompt = prompt + skills_section
    return prompt


# Injection module paths (GAT v7.0) — kernel substrate (Phase 2 Migration)
INJECTION_MODULES_PATH = Path(__file__).parent.parent.parent / ".prompts" / "injections"


def _inject_modular_content(prompt: str) -> str:
    """Inject shared content from modular injection files and database.

    GAT v7.0: Replaces <!-- INJECT:XXX --> placeholders with shared content.
    This keeps agent templates minimal while sharing common content.

    Injection sources:
    - BLOB_PROTOCOL: Database (agents.evaluation_metrics_templates)
    - OPERATIONAL_BEHAVIORS: Filesystem (shared behaviors)
    - HIERARCHY: Filesystem (hierarchy template)
    """
    # First, apply database-based injections (BLOB protocol)
    prompt = inject_all_templates(prompt)

    # Then, apply filesystem-based injections for remaining placeholders
    filesystem_injection_map = {
        "<!-- INJECT:OPERATIONAL_BEHAVIORS -->": "operational_behaviors.md",
        "<!-- INJECT:HIERARCHY -->": "hierarchy_template.md",
    }

    for placeholder, filename in filesystem_injection_map.items():
        if placeholder in prompt:
            injection_path = INJECTION_MODULES_PATH / filename
            if injection_path.exists():
                content = injection_path.read_text(encoding="utf-8")
                prompt = prompt.replace(placeholder, content)
            else:
                # Leave placeholder with note if file missing
                prompt = prompt.replace(placeholder, f"*[Injection module not found: {filename}]*")

    # Handle SKILLS injection point separately (already handled by _inject_skills)
    # Just clean up the placeholder if present
    if "<!-- INJECT:SKILLS -->" in prompt:
        prompt = prompt.replace("<!-- INJECT:SKILLS -->", "")

    return prompt


def _build_agent_header(
    agent_name: str,
    metadata: AgentMetadata,
    level: str,
    specialty: str | None,
    agent_skills: list[dict] | None = None,
) -> str:
    """Build header with agent parameters.

    STORY-023-002: Now accepts pre-fetched skills to avoid duplicate DB query.
    """
    header_parts = [f"# Agent: {agent_name}"]
    if agent_name.endswith("_dev"):
        header_parts.append(f"**Level**: {level}")
    if agent_name.endswith("_sme") and specialty:
        header_parts.append(f"**Specialty**: {specialty}")
    if metadata.levels_available and level in metadata.levels_available:
        header_parts.append(f"**Academic Level**: {level}")
        header_parts.append(f"**Available Levels**: {', '.join(metadata.levels_available)}")

    if agent_skills:
        header_parts.append(f"**Skills**: {len(agent_skills)} assigned")

    return "\n".join(header_parts)


def _list_agents_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for listing agents, returning a Result.

    Args:
        arguments: Tool arguments containing optional level and team filters.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        level_filter = arguments.get("level")
        team_filter = arguments.get("team")

        agents = list(AGENT_INDEX.agents.values())

        # Apply level filter
        if level_filter:
            if level_filter == "consolidated":
                agents = [
                    a for a in agents if a.level == "consolidated" or a.name.endswith("_dev") or a.name.endswith("_sme")
                ]
            else:
                agents = [a for a in agents if a.level == level_filter]

        # Apply team filter
        if team_filter:
            agents = [a for a in agents if team_filter.lower() in a.name.lower()]

        # Group by level
        by_level: dict[str, list[AgentMetadata]] = {}
        for agent in agents:
            level_key = agent.level
            if agent.name.endswith("_dev"):
                level_key = "dev (consolidated)"
            elif agent.name.endswith("_sme"):
                level_key = "sme (consolidated)"
            if level_key not in by_level:
                by_level[level_key] = []
            by_level[level_key].append(agent)

        result_lines = [f"Total agents: {len(agents)}\n"]

        level_order = [
            "dev (consolidated)",
            "sme (consolidated)",
            "consolidated",
            "architect",
            "senior",
            "developer",
            "apprentice",
            "sme",
            "professor",
            "postdoc",
            "graduate",
        ]
        for level in level_order:
            if level in by_level:
                result_lines.append(f"\n## {level.upper()} ({len(by_level[level])})")
                for agent in sorted(by_level[level], key=lambda a: a.name)[:15]:
                    result_lines.append(f"- {agent.name}: {agent.description[:60]}...")
                if len(by_level[level]) > 15:
                    result_lines.append(f"  ... and {len(by_level[level]) - 15} more")

        return Ok([TextContent(type="text", text="\n".join(result_lines))])
    except Exception as e:
        return Err(f"Error listing agents: {e}")


async def handle_list_agents(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle list_agents tool call."""
    result = _list_agents_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _record_agent_result_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for recording agent result, returning a Result.

    Sprint 108: Fixed KeyError by using .get() with validation.

    Args:
        arguments: Tool arguments containing agent_name, task, status, summary.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        agent_name = arguments.get("agent_name")
        if not agent_name:
            return Ok(error_response(not_found_error("parameter", "agent_name", suggestions=["Provide agent_name"])))

        task = arguments.get("task", "unknown")
        status = arguments.get("status", "complete")
        summary = arguments.get("summary", "")

        invocation_result = {
            "status": status,
            "summary": summary,
            "files_modified": arguments.get("files_modified", []),
        }

        log_invocation(agent_name, task, invocation_result)

        return Ok(
            [
                TextContent(
                    type="text",
                    text=f"Recorded result for {agent_name}: {status}",
                )
            ]
        )
    except Exception as e:
        return Err(f"Error recording agent result: {e}")


async def handle_record_agent_result(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle record_agent_result tool call."""
    result = _record_agent_result_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _get_agent_skills_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting agent skills, returning a Result.

    Sprint 017G: Updated to use database-based skill assignments instead of
    deprecated file-based skill_profiles directory.
    Sprint 030: Renamed agent_slug -> agent_name (matches DB column).
    Sprint 031: Added type guard for mypy compliance.

    Args:
        arguments: Tool arguments containing agent_name (or legacy agent_slug).

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        agent_name = arguments.get("agent_name") or arguments.get("agent_slug")  # backward compat
        if not agent_name:
            return Ok([TextContent(type="text", text="Error: agent_name is required")])
        assert isinstance(agent_name, str)  # Type narrowing for mypy

        # Try database first (preferred source)
        if is_database_available():
            skills = get_agent_skills_from_db(agent_name)
            if skills:
                # Format skills as readable output
                output = format_skills_for_injection(skills)
                summary = f"Agent: {agent_name}\nTotal skills: {len(skills)}\n"
                return Ok([TextContent(type="text", text=summary + output)])

        # No skills found in database
        hint = f"mcp__agents__assign_skill_to_agent(agent_name='{agent_name}', skill_id='<skill-id>')"
        return Ok(
            [
                TextContent(
                    type="text",
                    text=f"No skills assigned to agent: {agent_name}\n\nTo assign skills, use: {hint}",
                )
            ]
        )
    except Exception as e:
        return Err(f"Error getting agent skills: {e}")


async def handle_get_agent_skills(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_agent_skills tool call."""
    result = _get_agent_skills_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _refresh_agent_index_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for refreshing agent index, returning a Result.

    Args:
        arguments: Tool arguments (currently unused).

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        agent_count, keyword_count, added_agents = refresh_agent_index()

        result_lines = [
            "Agent index refreshed successfully.",
            f"Total agents: {agent_count}",
            f"Total keywords: {keyword_count}",
        ]

        if added_agents:
            result_lines.append(f"\nNewly discovered agents ({len(added_agents)}):")
            for agent in sorted(added_agents)[:20]:
                result_lines.append(f"  - {agent}")
            if len(added_agents) > 20:
                result_lines.append(f"  ... and {len(added_agents) - 20} more")

        return Ok([TextContent(type="text", text="\n".join(result_lines))])
    except Exception as e:
        return Err(f"Error refreshing agent index: {e}")


async def handle_refresh_agent_index(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle refresh_agent_index tool call."""
    result = _refresh_agent_index_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _health_check_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for health check, returning a Result.

    STORY-080-003: Returns server health status including:
    - Agent count per indexed directory
    - Database connection status
    - Cache statistics
    - Indexed roots

    Args:
        arguments: Tool arguments (currently unused).

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    try:
        from ..agents import AGENT_ROOTS
        from ..cache import get_cache_stats

        # Get agent count
        agent_count = len(AGENT_INDEX.agents)
        keyword_count = sum(len(v) for v in AGENT_INDEX.keywords.values())

        # Check database status
        db_available = is_database_available()

        # Get cache stats
        cache_stats = get_cache_stats()

        # Status reflects all critical components
        if agent_count > 0 and db_available:
            result_status = "ok"
        elif agent_count > 0:
            result_status = "degraded"  # Agents loaded but DB unavailable
        else:
            result_status = "degraded"  # No agents loaded

        result_lines = [
            "# MCP Server Health Check",
            "",
            f"**Status**: {result_status.upper()}",
            f"**Agents loaded**: {agent_count}",
            f"**Keywords indexed**: {keyword_count}",
            f"**Database available**: {'Yes' if db_available else 'No'}",
            "",
            "## Indexed Agent Directories",
        ]

        # Report each indexed root
        for root in AGENT_ROOTS:
            root_exists = root.exists()
            if root_exists:
                md_count = len(list(root.rglob("*.md")))
                result_lines.append(f"- {root.name}: {md_count} files")
            else:
                result_lines.append(f"- {root.name}: NOT FOUND")

        result_lines.extend(
            [
                "",
                "## Cache Stats",
                f"- Size: {cache_stats.get('size', 0)}",
                f"- Hits: {cache_stats.get('hits', 0)}",
                f"- Misses: {cache_stats.get('misses', 0)}",
            ]
        )

        return Ok([TextContent(type="text", text="\n".join(result_lines))])
    except Exception as e:
        return Err(f"Error performing health check: {e}")


async def handle_health_check(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle health_check tool call."""
    result = _health_check_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))
