"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Handler modules for MCP server tools.

This package contains domain-specific handlers that implement tool logic.
Each handler takes an arguments dict and returns a list of TextContent.
"""

from ..content.handlers import (
    handle_create_content_item,
    handle_get_content_status,
    handle_publish_content,
    handle_submit_bias_check,
    handle_validate_latex,
)
from .agent_handlers import (
    handle_find_expert,
    handle_get_agent_prompt,
    handle_get_agent_skills,
    handle_health_check,
    handle_list_agents,
    handle_record_agent_result,
    handle_refresh_agent_index,
)
from .assignment_handlers import (
    handle_assign_skill_to_agent,
    handle_bulk_assign_skills,
    handle_record_skill_invocation,
    handle_remove_skill_from_agent,
    handle_update_skill_proficiency,
)
from .autoskill_handlers import (
    handle_autoskill_check_structural_compliance,
    handle_autoskill_commit_skill,
    handle_autoskill_detect_family,
)
from .cartographer_handlers import handle_validate_blob_congruence
from .crystallizer_handlers import (
    handle_crystallize_lift,
    handle_crystallize_scan,
    handle_get_crystallized_constants,
    handle_run_crystallizer_scan,
    run_crystallizer_scan,
)
from .education_handlers import (
    handle_education_bridge_to_content,
    handle_education_generate_atoms,
    handle_education_get_section,
    handle_education_list_lessons,
    handle_education_search_sections,
)
from .evaluation_handlers import (
    handle_blob_health_check,
    handle_get_sprint_autoskill_summary,
    handle_query_sprint_lessons,
    handle_submit_evaluation_end,
    handle_submit_evaluation_start,
)
from .graphiti_handlers import (
    handle_get_agent_history,
    handle_search_agent_knowledge,
)
from .hook_handlers import (
    handle_get_agent_hooks,
    handle_list_hook_definitions,
    handle_register_hooks,
    handle_unregister_hooks,
)
from .memory_handlers import (
    handle_get_agent_calibration,
    handle_get_session_context,
    handle_list_sessions,
    handle_recall_notes,
    handle_save_learning,
    handle_take_note,
)
from .ontology_handlers import (
    handle_find_layer_by_name,
    handle_get_layer_ancestors,
    handle_get_layer_children,
    handle_get_layer_details,
    handle_list_abstraction_layers,
)
from .sentinel_handlers import (
    handle_sentinel_get_alerts,
    handle_sentinel_get_calibration_stats,
    handle_sentinel_list_observations,
    handle_sentinel_log_observation,
    handle_sentinel_raise_alert,
    handle_sentinel_resolve_alert,
)
from .skill_handlers import (
    handle_get_skill_context,
    handle_get_skill_invocations,
    handle_get_skill_stats,
    handle_skills_get,
    handle_skills_list,
    handle_skills_render,
    handle_skills_scaffold,
)
from .spawn_handlers import (
    handle_get_subagent_lineage,
    handle_spawn_subagent,
    handle_update_subagent_status,
)
from .workflow_handlers import (
    handle_create_daily_sprint,
    handle_enqueue_workflow_command,
    handle_find_matching_agent,
    handle_get_pending_workflow_commands,
    handle_get_workflow_events,
    handle_get_workflow_status,
    handle_start_workflow,
    handle_submit_workflow_eval,
)

__all__ = [
    # Agent handlers
    "handle_find_expert",
    "handle_get_agent_prompt",
    "handle_health_check",
    "handle_list_agents",
    "handle_record_agent_result",
    "handle_get_agent_skills",
    "handle_refresh_agent_index",
    # Skill handlers
    "handle_get_skill_context",
    "handle_skills_list",
    "handle_skills_get",
    "handle_skills_render",
    "handle_skills_scaffold",
    # Sprint 048 - Skill invocation tracking
    "handle_get_skill_invocations",
    "handle_get_skill_stats",
    # Evaluation handlers (v6.2 - BLOB protocol)
    "handle_submit_evaluation_start",
    "handle_submit_evaluation_end",
    # Sprint 048 - Autoskill integration
    "handle_query_sprint_lessons",
    "handle_get_sprint_autoskill_summary",
    # Assignment handlers
    "handle_assign_skill_to_agent",
    "handle_remove_skill_from_agent",
    "handle_bulk_assign_skills",
    "handle_update_skill_proficiency",
    "handle_record_skill_invocation",
    # Workflow handlers
    "handle_start_workflow",
    "handle_get_workflow_status",
    "handle_find_matching_agent",
    "handle_submit_workflow_eval",
    "handle_enqueue_workflow_command",
    "handle_get_pending_workflow_commands",
    "handle_get_workflow_events",
    "handle_create_daily_sprint",
    # Content Factory handlers
    "handle_create_content_item",
    "handle_submit_bias_check",
    "handle_validate_latex",
    "handle_publish_content",
    "handle_get_content_status",
    # Ontology handlers
    "handle_list_abstraction_layers",
    "handle_get_layer_details",
    "handle_get_layer_children",
    "handle_get_layer_ancestors",
    "handle_find_layer_by_name",
    # Memory layer handlers (Sprint 036 - CONFUCIUS SDK)
    "handle_take_note",
    "handle_recall_notes",
    "handle_get_session_context",
    "handle_save_learning",
    "handle_list_sessions",
    "handle_get_agent_calibration",
    # Graphiti knowledge graph handlers (Sprint 041)
    "handle_search_agent_knowledge",
    "handle_get_agent_history",
    # Education Engine handlers (Sprint 040)
    "handle_education_list_lessons",
    "handle_education_get_section",
    "handle_education_search_sections",
    "handle_education_generate_atoms",
    "handle_education_bridge_to_content",
    # Hook handlers (Sprint 046)
    "handle_register_hooks",
    "handle_unregister_hooks",
    "handle_get_agent_hooks",
    "handle_list_hook_definitions",
    # Spawn handlers (Sprint 112)
    "handle_spawn_subagent",
    "handle_update_subagent_status",
    "handle_get_subagent_lineage",
    # Sentinel handlers (Sprint 105-0)
    "handle_sentinel_list_observations",
    "handle_sentinel_log_observation",
    "handle_sentinel_raise_alert",
    "handle_sentinel_get_alerts",
    "handle_sentinel_resolve_alert",
    "handle_sentinel_get_calibration_stats",
    # Cartographer handlers (Sprint 113)
    "handle_validate_blob_congruence",
    # Crystallizer handlers (Sprint 113 - L0-006, Sprint 148, Sprint 154-0)
    "handle_run_crystallizer_scan",
    "handle_get_crystallized_constants",
    "handle_crystallize_scan",
    "handle_crystallize_lift",
    "run_crystallizer_scan",
    # BLOB Health Check (Sprint 113-0 - STORY-113-0-001)
    "handle_blob_health_check",
    # Autoskill Git Operations (Sprint 126)
    "handle_autoskill_commit_skill",
    "handle_autoskill_detect_family",
    # Autoskill Structural Compliance (Sprint 200)
    "handle_autoskill_check_structural_compliance",
]
