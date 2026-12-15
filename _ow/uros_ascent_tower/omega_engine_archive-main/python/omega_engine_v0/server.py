"""
--- yaml
title: server
file_name: server.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Agents MCP Server

Exposes the agent hierarchy to Claude Code via MCP tools.
Agents can be discovered by topic/keyword and their prompts injected into context.
Supports skill profile retrieval and structured output submission to database.

Architecture:
    server.py - Main entry point (this file: ~80 lines)
    tool_definitions.py - Tool schema definitions
    handlers/ - Tool handler implementations
        agent_handlers.py - find_expert, get_agent_prompt, list_agents, etc.
        assignment_handlers.py - skill assignment CRUD
        metrics_handlers.py - agent output metrics
        skill_handlers.py - skills_list, skills_get, skills_render, skills_scaffold
    agents.py - Agent indexing and search
    skills.py - Skill package management
    database.py - Database connection utilities
    config.py - Configuration constants
"""

import logging
from typing import Any

from mcp.server import Server
from mcp.server.stdio import stdio_server
from mcp.types import TextContent, Tool

from .cache import request_cache
from .config import AUTH_EXEMPT_TOOLS, MCP_API_KEY, MCP_AUTH_REQUIRED
from .handlers import (
    handle_assign_skill_to_agent,
    handle_autoskill_check_structural_compliance,
    handle_blob_health_check,
    handle_bulk_assign_skills,
    handle_create_content_item,
    handle_create_daily_sprint,
    handle_crystallize_lift,
    handle_crystallize_scan,
    handle_education_bridge_to_content,
    handle_education_generate_atoms,
    handle_education_get_section,
    handle_education_list_lessons,
    handle_education_search_sections,
    handle_enqueue_workflow_command,
    handle_find_expert,
    handle_find_layer_by_name,
    handle_find_matching_agent,
    handle_get_agent_calibration,
    handle_get_agent_history,
    handle_get_agent_hooks,
    handle_get_agent_prompt,
    handle_get_agent_skills,
    handle_get_content_status,
    handle_get_crystallized_constants,
    handle_get_layer_ancestors,
    handle_get_layer_children,
    handle_get_layer_details,
    handle_get_pending_workflow_commands,
    handle_get_session_context,
    handle_get_skill_context,
    handle_get_skill_invocations,
    handle_get_skill_stats,
    handle_get_sprint_autoskill_summary,
    handle_get_subagent_lineage,
    handle_get_workflow_events,
    handle_get_workflow_status,
    handle_health_check,
    handle_list_abstraction_layers,
    handle_list_agents,
    handle_list_hook_definitions,
    handle_list_sessions,
    handle_publish_content,
    handle_query_sprint_lessons,
    handle_recall_notes,
    handle_record_agent_result,
    handle_record_skill_invocation,
    handle_refresh_agent_index,
    handle_register_hooks,
    handle_remove_skill_from_agent,
    handle_run_crystallizer_scan,
    handle_save_learning,
    handle_search_agent_knowledge,
    handle_sentinel_get_alerts,
    handle_sentinel_get_calibration_stats,
    handle_sentinel_list_observations,
    handle_sentinel_log_observation,
    handle_sentinel_raise_alert,
    handle_sentinel_resolve_alert,
    handle_skills_get,
    handle_skills_list,
    handle_skills_render,
    handle_skills_scaffold,
    handle_spawn_subagent,
    handle_start_workflow,
    handle_submit_bias_check,
    handle_submit_evaluation_end,
    handle_submit_evaluation_start,
    handle_submit_workflow_eval,
    handle_take_note,
    handle_unregister_hooks,
    handle_update_skill_proficiency,
    handle_update_subagent_status,
    handle_validate_blob_congruence,
    handle_validate_latex,
)
from .tool_definitions import get_all_tools

logger = logging.getLogger(__name__)

# MCP Server instance
app = Server("agents-mcp")


# Tool handler dispatch table - maps tool names to handler functions
TOOL_HANDLERS = {
    # Agent handlers
    "find_expert": handle_find_expert,
    "get_agent_prompt": handle_get_agent_prompt,
    "list_agents": handle_list_agents,
    "record_agent_result": handle_record_agent_result,
    "get_agent_skills": handle_get_agent_skills,
    "refresh_agent_index": handle_refresh_agent_index,
    "health_check": handle_health_check,
    # Commitment/Outcome handlers (v7.0, formerly BLOB protocol)
    "submit_commitment": handle_submit_evaluation_start,  # Sprint 108: preferred name
    "submit_outcome": handle_submit_evaluation_end,  # Sprint 108: preferred name
    "submit_evaluation_start": handle_submit_evaluation_start,  # Deprecated alias
    "submit_evaluation_end": handle_submit_evaluation_end,  # Deprecated alias
    # Assignment handlers
    "assign_skill_to_agent": handle_assign_skill_to_agent,
    "remove_skill_from_agent": handle_remove_skill_from_agent,
    "bulk_assign_skills": handle_bulk_assign_skills,
    "update_skill_proficiency": handle_update_skill_proficiency,
    "record_skill_invocation": handle_record_skill_invocation,
    # Skill handlers
    "get_skill_context": handle_get_skill_context,
    "skills_list": handle_skills_list,
    "skills_get": handle_skills_get,
    "skills_render": handle_skills_render,
    "skills_scaffold": handle_skills_scaffold,
    # Workflow handlers
    "start_workflow": handle_start_workflow,
    "get_workflow_status": handle_get_workflow_status,
    "find_matching_agent": handle_find_matching_agent,
    "submit_workflow_eval": handle_submit_workflow_eval,
    "enqueue_workflow_command": handle_enqueue_workflow_command,
    "get_pending_workflow_commands": handle_get_pending_workflow_commands,
    "get_workflow_events": handle_get_workflow_events,
    "create_daily_sprint": handle_create_daily_sprint,
    # Content Factory handlers
    "create_content_item": handle_create_content_item,
    "submit_bias_check": handle_submit_bias_check,
    "validate_latex": handle_validate_latex,
    "publish_content": handle_publish_content,
    "get_content_status": handle_get_content_status,
    # Ontology handlers (Sprint 029)
    "list_abstraction_layers": handle_list_abstraction_layers,
    "get_layer_details": handle_get_layer_details,
    "get_layer_children": handle_get_layer_children,
    "get_layer_ancestors": handle_get_layer_ancestors,
    "find_layer_by_name": handle_find_layer_by_name,
    # Memory layer handlers (Sprint 036 - CONFUCIUS SDK)
    "take_note": handle_take_note,
    "recall_notes": handle_recall_notes,
    "get_session_context": handle_get_session_context,
    "save_learning": handle_save_learning,
    "list_sessions": handle_list_sessions,
    "get_agent_calibration": handle_get_agent_calibration,
    # Graphiti knowledge graph handlers (Sprint 041)
    "search_agent_knowledge": handle_search_agent_knowledge,
    "get_agent_history": handle_get_agent_history,
    # Education Engine handlers (Sprint 040)
    "education_list_lessons": handle_education_list_lessons,
    "education_get_section": handle_education_get_section,
    "education_search_sections": handle_education_search_sections,
    "education_generate_atoms": handle_education_generate_atoms,
    "education_bridge_to_content": handle_education_bridge_to_content,
    # Hook handlers (Sprint 046)
    "register_hooks": handle_register_hooks,
    "unregister_hooks": handle_unregister_hooks,
    "get_agent_hooks": handle_get_agent_hooks,
    "list_hook_definitions": handle_list_hook_definitions,
    # Sprint 048 - Skill tracking & autoskill integration
    "get_skill_invocations": handle_get_skill_invocations,
    "get_skill_stats": handle_get_skill_stats,
    "query_sprint_lessons": handle_query_sprint_lessons,
    "get_sprint_autoskill_summary": handle_get_sprint_autoskill_summary,
    # Spawn handlers (Sprint 112 - subagent lineage tracking)
    "spawn_subagent": handle_spawn_subagent,
    "update_subagent_status": handle_update_subagent_status,
    "get_subagent_lineage": handle_get_subagent_lineage,
    # Sentinel handlers (Sprint 105-0)
    "sentinel_list_observations": handle_sentinel_list_observations,
    "sentinel_log_observation": handle_sentinel_log_observation,
    "sentinel_raise_alert": handle_sentinel_raise_alert,
    "sentinel_get_alerts": handle_sentinel_get_alerts,
    "sentinel_resolve_alert": handle_sentinel_resolve_alert,
    "sentinel_get_calibration_stats": handle_sentinel_get_calibration_stats,
    # Cartographer congruence handler (Sprint 113)
    "validate_blob_congruence": handle_validate_blob_congruence,
    # Crystallizer handlers (Sprint 113 - L0-006, Sprint 148)
    "run_crystallizer_scan": handle_run_crystallizer_scan,
    "get_crystallized_constants": handle_get_crystallized_constants,
    "crystallize_scan": handle_crystallize_scan,
    "crystallize_lift": handle_crystallize_lift,
    # BLOB Health Check (Sprint 113-0 - STORY-113-0-001)
    "blob_health_check": handle_blob_health_check,
    # Autoskill Structural Compliance (Sprint 200)
    "autoskill_check_structural_compliance": handle_autoskill_check_structural_compliance,
}


@app.list_tools()
async def list_tools() -> list[Tool]:
    """List all available MCP tools."""
    return get_all_tools()


def _check_auth(name: str, arguments: dict[str, Any]) -> str | None:
    """Check authentication for a tool call.

    DEBT-001: API key authentication for MCP server.

    Args:
        name: Tool name being called.
        arguments: Tool arguments (may contain _api_key).

    Returns:
        None if authenticated, error message otherwise.
    """
    # Skip auth if not required
    if not MCP_AUTH_REQUIRED:
        return None

    # Allow exempt tools without auth
    if name in AUTH_EXEMPT_TOOLS:
        return None

    # Check API key
    provided_key = arguments.pop("_api_key", None)  # Remove from args
    if provided_key is None:
        return f"Authentication required for tool '{name}'. Set MCP_API_KEY env var and pass _api_key argument."

    if provided_key != MCP_API_KEY:
        # Log auth failure for security monitoring
        from .security.audit import audit_auth_failure

        audit_auth_failure(tool=name, reason="invalid_api_key", caller="unknown")
        return "Invalid API key"

    return None


@app.call_tool()
async def call_tool(name: str, arguments: dict[str, Any]) -> list[TextContent]:
    """
    Handle tool calls via dispatch table.

    This replaces the original 600+ line if/elif chain with a simple
    dictionary lookup, reducing cyclomatic complexity from 115 to ~3.

    STORY-023-006: Clears request cache after each tool call to prevent
    stale data from persisting across requests.

    DEBT-001: Added API key authentication check.
    """
    # Check authentication
    auth_error = _check_auth(name, arguments)
    if auth_error:
        return [TextContent(type="text", text=f"Authentication error: {auth_error}")]

    handler = TOOL_HANDLERS.get(name)
    if handler is None:
        return [TextContent(type="text", text=f"Unknown tool: {name}")]
    try:
        return await handler(arguments)
    finally:
        # Clear request-scoped cache after each tool call
        stats = request_cache.stats()
        if stats["total"] > 0:
            logger.debug(f"Request cache stats: {stats}")
        request_cache.clear()


async def main() -> None:
    """Run the MCP server."""
    async with stdio_server() as (read_stream, write_stream):
        await app.run(read_stream, write_stream, app.create_initialization_options())


if __name__ == "__main__":
    import asyncio

    asyncio.run(main())
