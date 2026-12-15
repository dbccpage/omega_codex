"""
--- yaml
title: tool_definitions
file_name: tool_definitions.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Tool definitions for the agents MCP server.

This module contains all Tool schema definitions for the MCP server.
Tool handlers are in the handlers/ package.
"""

from mcp.types import Tool


def get_all_tools() -> list[Tool]:
    """Return all tool definitions for the MCP server."""
    return [
        Tool(
            name="find_expert",
            description="Find an expert agent for a topic. Returns matching agents with their descriptions.",
            inputSchema={
                "type": "object",
                "properties": {
                    "topic": {
                        "type": "string",
                        "description": (
                            "The topic or skill area to find an expert for "
                            "(e.g., 'postgresql performance', 'react frontend', 'security')"
                        ),
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum number of agents to return",
                        "default": 5,
                    },
                },
                "required": ["topic"],
            },
        ),
        Tool(
            name="get_agent_prompt",
            description=(
                "Get the full prompt/instructions for an agent. For consolidated agents, specify level or specialty."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "The agent name (e.g., 'aiml_dev', 'database_sme', 'developers_dev')",
                    },
                    "level": {
                        "type": "string",
                        "description": "For *_dev agents: the seniority level to operate at",
                        "enum": [
                            "architect",
                            "senior",
                            "developer",
                            "apprentice",
                            "professor",
                            "postdoc",
                            "graduate",
                            "undergraduate",
                            "novice",
                        ],
                    },
                    "specialty": {
                        "type": "string",
                        "description": (
                            "For *_sme agents: the specialty area to activate "
                            "(e.g., 'pytorch', 'fastapi', 'postgres_indexing')"
                        ),
                    },
                },
                "required": ["agent_name"],
            },
        ),
        Tool(
            name="list_agents",
            description="List all available agents, optionally filtered by level or type.",
            inputSchema={
                "type": "object",
                "properties": {
                    "level": {
                        "type": "string",
                        "description": (
                            "Filter by level: consolidated, sme, architect, senior, "
                            "developer, apprentice, professor, postdoc, graduate"
                        ),
                        "enum": [
                            "consolidated",
                            "sme",
                            "architect",
                            "senior",
                            "developer",
                            "apprentice",
                            "professor",
                            "postdoc",
                            "graduate",
                        ],
                    },
                    "team": {
                        "type": "string",
                        "description": "Filter by SADC team: aiml, database, developers, devops, qa, security, etc.",
                    },
                },
            },
        ),
        Tool(
            name="record_agent_result",
            description="Record the result of work done as an agent. Call this when completing a task.",
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "The agent that performed the work",
                    },
                    "task": {
                        "type": "string",
                        "description": "Brief description of the task",
                    },
                    "status": {
                        "type": "string",
                        "enum": ["complete", "blocked", "failed"],
                        "description": "Outcome status",
                    },
                    "files_modified": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "List of files modified",
                    },
                    "summary": {
                        "type": "string",
                        "description": "Summary of what was done",
                    },
                },
                "required": ["agent_name", "task", "status", "summary"],
            },
        ),
        Tool(
            name="get_agent_skills",
            description=(
                "Get the skill profile for an agent, showing their assigned skills, "
                "proficiency levels, and usage statistics."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "The agent name (e.g., 'blackrod', 'developers')",
                    }
                },
                "required": ["agent_name"],
            },
        ),
        Tool(
            name="refresh_agent_index",
            description=(
                "Refresh the in-memory agent index from filesystem. "
                "Use this after adding new agents to make them discoverable. "
                "Returns count of agents and any newly discovered agents."
            ),
            inputSchema={
                "type": "object",
                "properties": {},
            },
        ),
        Tool(
            name="assign_skill_to_agent",
            description=(
                "Assign a skill to an agent. Creates new assignment or updates existing (UPSERT). "
                "Use for sprint skill setup."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "The agent name (e.g., 'blackrod', 'developers')",
                    },
                    "skill_id": {
                        "type": "string",
                        "description": "The skill ID (e.g., 'code-review', 'debug')",
                    },
                    "proficiency": {
                        "type": "string",
                        "enum": ["basic", "intermediate", "advanced", "expert"],
                        "description": "Proficiency level (default: basic)",
                    },
                    "sprint_id": {
                        "type": "string",
                        "description": "Sprint ID for tracking (e.g., '005', '006')",
                    },
                    "assigned_by": {
                        "type": "string",
                        "description": "Who/what assigned the skill",
                    },
                    "notes": {
                        "type": "string",
                        "description": "Optional notes about the assignment",
                    },
                },
                "required": ["agent_name", "skill_id"],
            },
        ),
        Tool(
            name="remove_skill_from_agent",
            description="Remove a skill assignment from an agent. Use when skill is no longer relevant.",
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "The agent name",
                    },
                    "skill_id": {
                        "type": "string",
                        "description": "The skill ID to remove",
                    },
                },
                "required": ["agent_name", "skill_id"],
            },
        ),
        Tool(
            name="bulk_assign_skills",
            description=(
                "Bulk assign skills from YAML configuration. Use for sprint skill setup with multiple agents."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "yaml_content": {
                        "type": "string",
                        "description": "YAML content with sprint_id, assignments (agent + skills list)",
                    },
                    "dry_run": {
                        "type": "boolean",
                        "description": "Validate without making changes",
                    },
                },
                "required": ["yaml_content"],
            },
        ),
        Tool(
            name="update_skill_proficiency",
            description="Update an agent's proficiency level for an existing skill assignment.",
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "The agent name",
                    },
                    "skill_id": {
                        "type": "string",
                        "description": "The skill ID",
                    },
                    "new_proficiency": {
                        "type": "string",
                        "enum": ["basic", "intermediate", "advanced", "expert"],
                        "description": "New proficiency level",
                    },
                },
                "required": ["agent_name", "skill_id", "new_proficiency"],
            },
        ),
        Tool(
            name="record_skill_invocation",
            description=(
                "Record that an agent used a skill. Increments counter, updates success rate. "
                "Creates assignment if not exists."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "The agent name",
                    },
                    "skill_id": {
                        "type": "string",
                        "description": "The skill ID that was invoked",
                    },
                    "success": {
                        "type": "boolean",
                        "description": "Whether the skill execution succeeded (default: true)",
                    },
                },
                "required": ["agent_name", "skill_id"],
            },
        ),
        # Skills Tools
        Tool(
            name="skills_list",
            description=(
                "List all Claude Code skill packages from .claude/skills/. "
                "Returns skill metadata including name, description, and template counts."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "prefix": {
                        "type": "string",
                        "description": "Optional prefix filter for skill slugs (e.g., 'fastapi', 'postgresql')",
                    },
                },
                "required": [],
            },
        ),
        Tool(
            name="skills_get",
            description=(
                "Get detailed information about a specific skill package including "
                "SKILL.md content, templates inventory, and examples."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "slug": {
                        "type": "string",
                        "description": "Skill identifier (sdlc.agents.skills.slug). Directory name, e.g. 'fastapi-endpoint', 'postgresql-dev'.",
                    },
                    "name": {
                        "type": "string",
                        "description": "Optional display name for lookup; slug is preferred.",
                    },
                },
                "required": ["slug"],
            },
        ),
        Tool(
            name="get_skill_context",
            description=(
                "Get raw markdown skill context from kernel skills by keyword match on filenames. "
                "For use by the orchestrator when activating an agent — returns text to inject as system prefix. "
                "Example queries: 'analyst', 'lambda 152', 'geometry', 'cartographer'."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Search query (e.g. agent name, 'lambda 152', 'geometry', 'diffgeo').",
                    },
                },
                "required": ["query"],
            },
        ),
        Tool(
            name="skills_render",
            description=(
                "Render a Jinja2 template from a skill package with provided parameters. "
                "Uses sandboxed environment and strict undefined mode for security."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "slug": {
                        "type": "string",
                        "description": "Skill identifier (sdlc.agents.skills.slug). Directory name, e.g. 'fastapi-endpoint'.",
                    },
                    "template_name": {
                        "type": "string",
                        "description": "The template filename in templates/ directory (e.g., 'crud_endpoint.py.j2')",
                    },
                    "params": {
                        "type": "object",
                        "description": (
                            "Parameters to pass to the Jinja2 template (e.g., {'Resource': 'User', 'resource': 'user'})"
                        ),
                        "additionalProperties": True,
                    },
                },
                "required": ["slug", "template_name", "params"],
            },
        ),
        Tool(
            name="skills_scaffold",
            description=(
                "Scaffold multiple files from skill templates with workspace policy enforcement. "
                "Supports dry-run mode for safe preview before writing."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "slug": {
                        "type": "string",
                        "description": "Skill identifier (sdlc.agents.skills.slug). Directory name, e.g. 'fastapi-endpoint'.",
                    },
                    "templates": {
                        "type": "array",
                        "description": "List of template mappings to scaffold",
                        "items": {
                            "type": "object",
                            "properties": {
                                "template_name": {
                                    "type": "string",
                                    "description": "Template filename in templates/ directory",
                                },
                                "output_path": {
                                    "type": "string",
                                    "description": "Relative path from repo root for output file",
                                },
                            },
                            "required": ["template_name", "output_path"],
                        },
                    },
                    "params": {
                        "type": "object",
                        "description": "Parameters to pass to all templates",
                        "additionalProperties": True,
                    },
                    "dry_run": {
                        "type": "boolean",
                        "description": "If true, preview output without writing files (default: true)",
                        "default": True,
                    },
                    "overwrite": {
                        "type": "boolean",
                        "description": "If true, overwrite existing files (default: false)",
                        "default": False,
                    },
                    "agent_name": {
                        "type": "string",
                        "description": ("Optional agent name for invocation tracking (e.g., 'developers', 'blackrod')"),
                    },
                },
                "required": ["slug", "templates", "params"],
            },
        ),
        # Commitment/Outcome Tools (v7.0, Sprint 108)
        # New preferred names (aliases for submit_evaluation_start/end)
        Tool(
            name="submit_commitment",
            description=(
                "Submit a Commitment (activation prediction) for the Commitment/Outcome protocol. "
                "Creates row in agents.evaluations_sprints with phase='start', predictions, and "
                "tamper-evident hash. MANDATORY: predictions MUST include p_success. "
                "Idempotent via start_client_request_id. Returns evaluation_id and start_hash for "
                "Outcome submission. Preferred over deprecated 'submit_evaluation_start'."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "start_client_request_id": {
                        "type": "string",
                        "description": (
                            "Client-generated UUID for idempotency (e.g., str(uuid.uuid4())). "
                            "Same ID on retry returns existing row without duplicate."
                        ),
                    },
                    "sprint_id": {
                        "type": "integer",
                        "description": "Sprint ID (INTEGER, e.g., 108 for Sprint 108)",
                    },
                    "agent_code": {
                        "type": "string",
                        "description": "Agent code (e.g., 'blackrod', 'developer_dev')",
                    },
                    "task_code": {
                        "type": "string",
                        "description": "Task identifier (e.g., 'STORY-108-001')",
                    },
                    "predictions": {
                        "type": "object",
                        "description": (
                            "Predictions object (MUST include p_success: float [0,1]). "
                            "Example: {'p_success': 0.85, 'confidence': 0.7}"
                        ),
                        "properties": {
                            "p_success": {
                                "type": "number",
                                "description": "Predicted probability of success [0, 1]",
                                "minimum": 0.0,
                                "maximum": 1.0,
                            },
                        },
                        "required": ["p_success"],
                    },
                    "schema_version": {
                        "type": "string",
                        "description": "Schema version (default '7.0')",
                        "default": "7.0",
                    },
                },
                "required": ["start_client_request_id", "sprint_id", "agent_code", "task_code", "predictions"],
            },
        ),
        Tool(
            name="submit_outcome",
            description=(
                "Submit an Outcome (deactivation actuals) for the Commitment/Outcome protocol. "
                "Creates row in agents.evaluations_sprints with phase='end', actuals, and computed "
                "Brier score. Two-Row Invariant: Every agent run writes exactly 2 rows "
                "(Commitment + Outcome). Idempotent via end_client_request_id. "
                "Preferred over deprecated 'submit_evaluation_end'."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "end_client_request_id": {
                        "type": "string",
                        "description": (
                            "Client-generated UUID for idempotency (e.g., str(uuid.uuid4())). "
                            "Same ID on retry returns existing row without duplicate update."
                        ),
                    },
                    "start_client_request_id": {
                        "type": "string",
                        "description": "start_client_request_id from the Commitment submission",
                    },
                    "agent_code": {
                        "type": "string",
                        "description": "Agent code (e.g., 'blackrod', 'developer_dev')",
                    },
                    "actuals": {
                        "type": "object",
                        "description": (
                            "Actuals object (MUST include actual: int (0 or 1)). "
                            "Example: {'actual': 1, 'notes': 'Task completed successfully'}"
                        ),
                        "properties": {
                            "actual": {
                                "type": "integer",
                                "description": "Actual outcome (0 = failure, 1 = success)",
                                "enum": [0, 1],
                            },
                        },
                        "required": ["actual"],
                    },
                    "outcome": {
                        "type": "object",
                        "description": "Outcome metadata (e.g., {'status': 'complete', 'duration_minutes': 45})",
                    },
                    "schema_version": {
                        "type": "string",
                        "description": "Schema version (default '7.0')",
                        "default": "7.0",
                    },
                },
                "required": ["end_client_request_id", "agent_code", "actuals", "outcome"],
            },
        ),
        # Deprecated evaluation tools (use submit_commitment / submit_outcome instead)
        Tool(
            name="submit_evaluation_start",
            description=(
                "DEPRECATED: Use 'submit_commitment' instead. "
                "Submit START evaluation for v5.3 protocol. Creates row in agents.evaluations_sprints "
                "with phase='start', predictions, and tamper-evident hash. MANDATORY: predictions MUST "
                "include estimated_duration_minutes or the call will FAIL. Idempotent via start_client_request_id. "
                "Returns evaluation_id and start_hash for END submission."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "start_client_request_id": {
                        "type": "string",
                        "description": (
                            "Client-generated UUID for idempotency (e.g., str(uuid.uuid4())). "
                            "Same ID on retry returns existing row without duplicate."
                        ),
                    },
                    "sprint_id": {
                        "type": "integer",
                        "description": "Sprint ID (INTEGER, e.g., 11 for Sprint 011)",
                    },
                    "agent_code": {
                        "type": "string",
                        "description": "Agent code (e.g., 'blackrod', 'developer_dev')",
                    },
                    "task_code": {
                        "type": "string",
                        "description": "Task identifier (e.g., 'review-001', 'STORY-011A2-10')",
                    },
                    "predictions": {
                        "type": "object",
                        "description": (
                            "Predictions object (MUST include p_success: float [0,1]). "
                            "Example: {'p_success': 0.85, 'confidence': 0.7}"
                        ),
                        "properties": {
                            "p_success": {
                                "type": "number",
                                "description": "Predicted probability of success [0, 1]",
                                "minimum": 0.0,
                                "maximum": 1.0,
                            },
                        },
                        "required": ["p_success"],
                    },
                    "schema_version": {
                        "type": "string",
                        "description": "Schema version (default '6.2')",
                        "default": "6.2",
                    },
                    "hfd_state": {
                        "type": "object",
                        "description": "Optional HFD (Honest, Frankfurt, Doubt) state snapshot",
                    },
                    "context": {
                        "type": "object",
                        "description": "Optional context metadata",
                    },
                },
                "required": ["start_client_request_id", "sprint_id", "agent_code", "task_code", "predictions"],
            },
        ),
        Tool(
            name="submit_evaluation_end",
            description=(
                "DEPRECATED: Use 'submit_outcome' instead. "
                "Submit END evaluation for v5.3 protocol. Creates row in agents.evaluations_sprints "
                "with phase='end', actuals, and computed Brier score. Two-Row Invariant: Every agent "
                "run writes exactly 2 rows (START + END). Idempotent via end_client_request_id. "
                "Requires either evaluation_id (from START) or start_client_request_id."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "end_client_request_id": {
                        "type": "string",
                        "description": (
                            "Client-generated UUID for idempotency (e.g., str(uuid.uuid4())). "
                            "Same ID on retry returns existing row without duplicate update."
                        ),
                    },
                    "epistemic_state_id": {
                        "type": "string",
                        "description": "Evaluation ID (UUID) from START response. Use start_client_request_id instead (preferred).",
                    },
                    "start_client_request_id": {
                        "type": "string",
                        "description": "Alternate lookup: use start_client_request_id if epistemic_state_id unknown",
                    },
                    "agent_code": {
                        "type": "string",
                        "description": "Agent code (e.g., 'blackrod', 'developer_dev')",
                    },
                    "actuals": {
                        "type": "object",
                        "description": (
                            "Actuals object (MUST include actual: int (0 or 1)). "
                            "Example: {'actual': 1, 'notes': 'Task completed successfully'}"
                        ),
                        "properties": {
                            "actual": {
                                "type": "integer",
                                "description": "Actual outcome (0 = failure, 1 = success)",
                                "enum": [0, 1],
                            },
                        },
                        "required": ["actual"],
                    },
                    "outcome": {
                        "type": "object",
                        "description": ("Outcome metadata (e.g., {'status': 'complete', 'duration_minutes': 45})"),
                    },
                    "schema_version": {
                        "type": "string",
                        "description": "Schema version (default '6.2')",
                        "default": "6.2",
                    },
                    "frankfurt_self_check": {
                        "type": "object",
                        "description": "Optional Frankfurt alignment self-check data",
                    },
                    "calibration_delta": {
                        "type": "object",
                        "description": "Optional calibration delta metadata",
                    },
                },
                "required": ["end_client_request_id", "agent_code", "actuals", "outcome"],
            },
        ),
        # STORY-034-003: Agent calibration query tool
        Tool(
            name="get_agent_calibration",
            description=(
                "Query historical Brier scores for an agent to assess prediction calibration quality and trends."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_code": {
                        "type": "string",
                        "description": "Agent code to query calibration for",
                    },
                    "lookback_days": {
                        "type": "integer",
                        "description": "Number of days to look back (default: 30)",
                        "default": 30,
                    },
                },
                "required": ["agent_code"],
            },
        ),
        # Workflow Tools
        Tool(
            name="start_workflow",
            description="Start a new workflow instance for sprint planning or execution.",
            inputSchema={
                "type": "object",
                "properties": {
                    "workflow_type": {
                        "type": "string",
                        "description": (
                            "Type of workflow to start: sprint_planning, sprint_execution, "
                            "sprint_planning_review, sprint_retrospective, daily_intake"
                        ),
                        "default": "sprint_planning",
                    },
                    "sprint_number": {
                        "type": "string",
                        "description": "Sprint identifier (e.g., '012', 'DAILY-20260109')",
                    },
                },
                "required": ["sprint_number"],
            },
        ),
        Tool(
            name="get_workflow_status",
            description="Get current status and progress of a workflow instance.",
            inputSchema={
                "type": "object",
                "properties": {
                    "instance_id": {
                        "type": "string",
                        "description": "UUID of the workflow instance",
                    },
                },
                "required": ["instance_id"],
            },
        ),
        Tool(
            name="find_matching_agent",
            description="Find the best matching agent for given requirements.",
            inputSchema={
                "type": "object",
                "properties": {
                    "required_capabilities": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Array of required capability names",
                        "default": [],
                    },
                    "required_tools": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Array of required tool names",
                        "default": [],
                    },
                    "required_role": {
                        "type": "string",
                        "description": "Required role (e.g., 'backend_dev', 'frontend_dev')",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum number of matches to return",
                        "default": 5,
                    },
                },
            },
        ),
        Tool(
            name="submit_workflow_eval",
            description="Submit activation (BLOB1) or deactivation (BLOB2) evaluation for a workflow.",
            inputSchema={
                "type": "object",
                "properties": {
                    "instance_id": {
                        "type": "string",
                        "description": "UUID of the workflow instance",
                    },
                    "agent_id": {
                        "type": "string",
                        "description": "UUID of the agent submitting the evaluation",
                    },
                    "eval_phase": {
                        "type": "string",
                        "description": "Phase: 'activation' (BLOB1) or 'deactivation' (BLOB2)",
                        "enum": ["activation", "deactivation"],
                    },
                    "template_id": {
                        "type": "string",
                        "description": "UUID of the evaluation template",
                    },
                    "eval_json": {
                        "type": "object",
                        "description": "Evaluation data matching the template schema",
                    },
                },
                "required": ["instance_id", "agent_id", "eval_phase"],
            },
        ),
        Tool(
            name="enqueue_workflow_command",
            description="Enqueue a command for async execution in the workflow.",
            inputSchema={
                "type": "object",
                "properties": {
                    "instance_id": {
                        "type": "string",
                        "description": "UUID of the workflow instance",
                    },
                    "command_type": {
                        "type": "string",
                        "description": (
                            "Type of command: SpawnOrchestrator, SpawnManager, SpawnSubagent, "
                            "CreateUOW, AssignWork, ExecuteWorkItem, CollectActivationEval, "
                            "CollectDeactivationEval, ValidateEval, WriteEval"
                        ),
                    },
                    "payload": {
                        "type": "object",
                        "description": "Command-specific payload data",
                    },
                    "target_agent_id": {
                        "type": "string",
                        "description": "UUID of target agent (if applicable)",
                    },
                    "target_agent_role": {
                        "type": "string",
                        "description": "Target agent role (if applicable)",
                    },
                },
                "required": ["instance_id", "command_type"],
            },
        ),
        Tool(
            name="get_pending_workflow_commands",
            description="Get pending commands in the workflow command queue.",
            inputSchema={
                "type": "object",
                "properties": {
                    "instance_id": {
                        "type": "string",
                        "description": "Filter by workflow instance UUID (optional)",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum commands to return",
                        "default": 10,
                    },
                },
            },
        ),
        Tool(
            name="get_workflow_events",
            description="Get event history for a workflow instance.",
            inputSchema={
                "type": "object",
                "properties": {
                    "instance_id": {
                        "type": "string",
                        "description": "UUID of the workflow instance",
                    },
                    "after_sequence": {
                        "type": "integer",
                        "description": "Return events after this sequence number",
                        "default": 0,
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum events to return",
                        "default": 50,
                    },
                },
                "required": ["instance_id"],
            },
        ),
        Tool(
            name="create_daily_sprint",
            description="Create a daily sprint bundling work items from various sources.",
            inputSchema={
                "type": "object",
                "properties": {
                    "work_items": {
                        "type": "array",
                        "description": "List of work item descriptions or objects with title/description",
                        "items": {
                            "oneOf": [
                                {"type": "string"},
                                {
                                    "type": "object",
                                    "properties": {
                                        "title": {"type": "string"},
                                        "description": {"type": "string"},
                                    },
                                },
                            ],
                        },
                    },
                    "sprint_prefix": {
                        "type": "string",
                        "description": "Prefix for sprint number (default: 'DAILY')",
                        "default": "DAILY",
                    },
                },
                "required": ["work_items"],
            },
        ),
        # Content Factory tools
        Tool(
            name="create_content_item",
            description="Create a new content item in the Content Factory pipeline.",
            inputSchema={
                "type": "object",
                "properties": {
                    "source_path": {
                        "type": "string",
                        "description": "Path to the source content file",
                    },
                    "source_type": {
                        "type": "string",
                        "enum": ["triangles", "sadc", "erc", "url"],
                        "description": "Type of source: triangles (curriculum), sadc (technical docs), erc (research), url (web content)",
                    },
                    "title": {
                        "type": "string",
                        "description": "Title for the content item",
                    },
                    "metadata": {
                        "type": "object",
                        "description": "Optional metadata for the content",
                    },
                },
                "required": ["source_path", "source_type", "title"],
            },
        ),
        Tool(
            name="submit_bias_check",
            description="Submit content for bias analysis. Part of the Content Factory quality pipeline.",
            inputSchema={
                "type": "object",
                "properties": {
                    "content_id": {
                        "type": "string",
                        "description": "UUID of the content item to check",
                    },
                    "content_text": {
                        "type": "string",
                        "description": "The text content to analyze for bias",
                    },
                },
                "required": ["content_id", "content_text"],
            },
        ),
        Tool(
            name="validate_latex",
            description="Validate LaTeX rendering in content. Checks for balanced braces and environments.",
            inputSchema={
                "type": "object",
                "properties": {
                    "content_id": {
                        "type": "string",
                        "description": "UUID of the content item",
                    },
                    "content_text": {
                        "type": "string",
                        "description": "The text content with LaTeX to validate",
                    },
                },
                "required": ["content_id", "content_text"],
            },
        ),
        Tool(
            name="publish_content",
            description="Publish content to a target platform (Hugo, WordPress, YouTube, TikTok).",
            inputSchema={
                "type": "object",
                "properties": {
                    "content_id": {
                        "type": "string",
                        "description": "UUID of the content item",
                    },
                    "output_id": {
                        "type": "string",
                        "description": "UUID of the specific output to publish",
                    },
                    "target": {
                        "type": "string",
                        "enum": ["hugo", "wordpress", "youtube", "tiktok"],
                        "description": "Publishing target platform",
                    },
                },
                "required": ["content_id", "output_id", "target"],
            },
        ),
        Tool(
            name="get_content_status",
            description="Get detailed content pipeline status including outputs, checks, and publications.",
            inputSchema={
                "type": "object",
                "properties": {
                    "content_id": {
                        "type": "string",
                        "description": "UUID of the content item",
                    },
                },
                "required": ["content_id"],
            },
        ),
        # Ontology tools (Sprint 029)
        Tool(
            name="list_abstraction_layers",
            description="List all abstraction layers in hierarchy order. Layers range from -1 (Anomalon root) through 5+ (development teams).",
            inputSchema={
                "type": "object",
                "properties": {
                    "min_layer": {
                        "type": "integer",
                        "description": "Minimum layer number to include (default: -1)",
                        "default": -1,
                    },
                    "max_layer": {
                        "type": "integer",
                        "description": "Maximum layer number to include (default: 10)",
                        "default": 10,
                    },
                },
            },
        ),
        Tool(
            name="get_layer_details",
            description="Get full details for a specific abstraction layer including all relations.",
            inputSchema={
                "type": "object",
                "properties": {
                    "layer_name": {
                        "type": "string",
                        "description": "Name of the layer (e.g., 'SADC', 'Logos Council', 'Anomalon')",
                    },
                },
                "required": ["layer_name"],
            },
        ),
        Tool(
            name="get_layer_children",
            description="Get all entities contained by an abstraction layer.",
            inputSchema={
                "type": "object",
                "properties": {
                    "layer_name": {
                        "type": "string",
                        "description": "Name of the parent layer",
                    },
                    "relation_type": {
                        "type": "string",
                        "description": "Type of relation to traverse",
                        "enum": ["CONTAINS", "PRODUCES", "GOVERNS", "DELEGATES_TO", "REPORTS_TO"],
                        "default": "CONTAINS",
                    },
                    "recursive": {
                        "type": "boolean",
                        "description": "Include all nested children (default: false)",
                        "default": False,
                    },
                },
                "required": ["layer_name"],
            },
        ),
        Tool(
            name="get_layer_ancestors",
            description="Trace path from a layer back to the root (Anomalon).",
            inputSchema={
                "type": "object",
                "properties": {
                    "layer_name": {
                        "type": "string",
                        "description": "Name of the layer to trace ancestors for",
                    },
                },
                "required": ["layer_name"],
            },
        ),
        Tool(
            name="find_layer_by_name",
            description="Find abstraction layers by name (supports fuzzy matching).",
            inputSchema={
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Search term to match against layer names, Greek names, or descriptions",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum results to return (default: 10)",
                        "default": 10,
                    },
                },
                "required": ["query"],
            },
        ),
        # =====================================================================
        # MEMORY LAYER TOOLS - Sprint 036 CONFUCIUS SDK
        # Session persistence, note-taking, and cross-session learning
        # =====================================================================
        Tool(
            name="take_note",
            description="Save a note to session memory for cross-session learning. Supports markdown content and tagging for searchability.",
            inputSchema={
                "type": "object",
                "properties": {
                    "content": {
                        "type": "string",
                        "description": "Note content (supports markdown formatting)",
                    },
                    "note_type": {
                        "type": "string",
                        "enum": ["insight", "decision", "followup", "learning"],
                        "description": "Type of note (default: insight)",
                        "default": "insight",
                    },
                    "tags": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Tags for searchability",
                    },
                    "session_id": {
                        "type": "string",
                        "description": "Optional session ID (defaults to today's date)",
                    },
                },
                "required": ["content"],
            },
        ),
        Tool(
            name="recall_notes",
            description="Search session memory for notes matching query, tags, or type. Returns most recent notes first.",
            inputSchema={
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Text search in note content",
                    },
                    "tags": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Filter by tags (OR logic)",
                    },
                    "note_type": {
                        "type": "string",
                        "enum": ["insight", "decision", "followup", "learning"],
                        "description": "Filter by note type",
                    },
                    "session_id": {
                        "type": "string",
                        "description": "Filter by session",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum results (default: 10)",
                        "default": 10,
                    },
                },
                "required": [],
            },
        ),
        Tool(
            name="get_session_context",
            description="Get full context for a session including notes, decisions, and followups. Use for handoffs between sessions.",
            inputSchema={
                "type": "object",
                "properties": {
                    "session_id": {
                        "type": "string",
                        "description": "Session ID to retrieve. If omitted, returns latest session.",
                    },
                },
                "required": [],
            },
        ),
        Tool(
            name="save_learning",
            description="Extract and save a reusable learning from the current session. Creates a permanent learning file.",
            inputSchema={
                "type": "object",
                "properties": {
                    "title": {
                        "type": "string",
                        "description": "Short title for the learning",
                    },
                    "content": {
                        "type": "string",
                        "description": "Full learning content (supports markdown)",
                    },
                    "source_session": {
                        "type": "string",
                        "description": "Session where this learning originated",
                    },
                    "tags": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Tags for categorization",
                    },
                },
                "required": ["title", "content"],
            },
        ),
        Tool(
            name="list_sessions",
            description="List recent memory sessions with metadata.",
            inputSchema={
                "type": "object",
                "properties": {
                    "limit": {
                        "type": "integer",
                        "description": "Maximum sessions to return (default: 10)",
                        "default": 10,
                    },
                },
                "required": [],
            },
        ),
        # =====================================================================
        # GRAPHITI KNOWLEDGE GRAPH TOOLS - Sprint 041
        # Semantic search and history for agent evaluations (requires GRAPHITI_ENABLED=true)
        # =====================================================================
        Tool(
            name="search_agent_knowledge",
            description=(
                "Search the knowledge graph for facts about agents, sprints, or tasks. "
                "Requires GRAPHITI_ENABLED=true. Returns empty results when disabled."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Natural language search query (e.g., 'What tasks has blackrod completed?')",
                    },
                    "agent_filter": {
                        "type": "string",
                        "description": "Filter results to specific agent (e.g., 'blackrod', 'developers')",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum number of results to return (default: 10)",
                        "default": 10,
                    },
                },
                "required": ["query"],
            },
        ),
        Tool(
            name="get_agent_history",
            description=(
                "Get temporal history of agent evaluations from the knowledge graph. "
                "Requires GRAPHITI_ENABLED=true. Returns empty results when disabled."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_code": {
                        "type": "string",
                        "description": "Agent code to get history for (e.g., 'blackrod', 'developers')",
                    },
                    "sprint_filter": {
                        "type": "integer",
                        "description": "Filter to specific sprint number",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum number of evaluations to return (default: 20)",
                        "default": 20,
                    },
                },
                "required": ["agent_code"],
            },
        ),
        # Education Engine tools
        Tool(
            name="education_list_lessons",
            description=(
                "List lessons in an educational course. Returns lesson codes, titles, and objectives. "
                "Use this to explore available educational content."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "course_code": {
                        "type": "string",
                        "description": "Course code (default: QM_TRIANGLES)",
                        "default": "QM_TRIANGLES",
                    },
                    "unit_number": {
                        "type": "integer",
                        "description": "Filter by unit number (optional)",
                    },
                },
            },
        ),
        Tool(
            name="education_get_section",
            description=(
                "Get the full content of a specific section. Returns title, big idea, summary, "
                "exercises, and full markdown content."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "section_code": {
                        "type": "string",
                        "description": "Section code (e.g., '001.06' for lesson 1, section 6)",
                    },
                },
                "required": ["section_code"],
            },
        ),
        Tool(
            name="education_search_sections",
            description=(
                "Search for sections matching a query. Searches titles, content, big ideas, and summaries. "
                "Returns matching sections with snippets showing where the query matched."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Search query (e.g., 'triangle rigidity', 'law of cosines')",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum results to return (default: 10)",
                        "default": 10,
                    },
                },
                "required": ["query"],
            },
        ),
        Tool(
            name="education_generate_atoms",
            description=(
                "Generate AtomSpec content specifications from an education section. "
                "Creates A-G atom types (hook, visual_proof, mind_blow, story, challenge, explainer, thread) "
                "with script prompts and visual prompts for content production."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "section_code": {
                        "type": "string",
                        "description": "Section code (e.g., '001.06')",
                    },
                    "atom_types": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": (
                            "List of atom types to generate. Options: A (hook), B (visual_proof), "
                            "C (mind_blow), D (story), E (challenge), F (explainer), G (thread). "
                            "Defaults to all types."
                        ),
                    },
                },
                "required": ["section_code"],
            },
        ),
        Tool(
            name="education_bridge_to_content",
            description=(
                "Create Content Factory items from an education section. Generates atoms and submits "
                "them to the Content Factory pipeline for production. Returns created content item IDs."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "section_code": {
                        "type": "string",
                        "description": "Section code (e.g., '001.06')",
                    },
                    "atom_types": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": (
                            "List of atom types to create. Options: A, B, C, D, E, F, G. Defaults to all types."
                        ),
                    },
                    "priority": {
                        "type": "string",
                        "enum": ["low", "medium", "high", "urgent"],
                        "description": "Content priority (default: medium)",
                        "default": "medium",
                    },
                },
                "required": ["section_code"],
            },
        ),
        # =====================================================================
        # HOOK MANAGEMENT TOOLS - Sprint 046
        # Per-agent hook registration for lifecycle events (PreToolUse, PostToolUse, Stop, etc.)
        # =====================================================================
        Tool(
            name="register_hooks",
            description=(
                "Register one or more hooks for an agent. Hooks can be scoped to specific sessions "
                "and have configurable priority and expiration. Use for BLOB auto-enforcement, "
                "quality gates, or custom lifecycle actions."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "Name of the agent to register hooks for (e.g., 'blackrod', 'developers')",
                    },
                    "hook_names": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "List of hook names to register (must exist in hook_definitions)",
                    },
                    "session_id": {
                        "type": "string",
                        "description": "Session scope (null = all sessions)",
                    },
                    "priority": {
                        "type": "integer",
                        "description": "Execution priority (lower = first, default: 0)",
                        "default": 0,
                    },
                    "config": {
                        "type": "object",
                        "description": "Hook-specific configuration (JSON)",
                    },
                    "assigned_by": {
                        "type": "string",
                        "description": "Who/what is assigning the hooks",
                    },
                    "expires_at": {
                        "type": "string",
                        "description": "Expiration timestamp (ISO 8601 format)",
                    },
                },
                "required": ["agent_name", "hook_names"],
            },
        ),
        Tool(
            name="unregister_hooks",
            description=(
                "Deactivate hook assignments for an agent. Can unregister specific hooks or all hooks. "
                "Does not delete the hook definitions, only the agent's assignments."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "Name of the agent",
                    },
                    "hook_names": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Specific hooks to unregister (all if not specified)",
                    },
                    "session_id": {
                        "type": "string",
                        "description": "Session scope filter",
                    },
                },
                "required": ["agent_name"],
            },
        ),
        Tool(
            name="get_agent_hooks",
            description=(
                "Get active hook assignments for an agent. Returns hook names, types, priorities, "
                "and configurations. Useful for debugging hook behavior."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "Name of the agent",
                    },
                    "session_id": {
                        "type": "string",
                        "description": "Filter by session (includes global + session-specific hooks)",
                    },
                    "include_expired": {
                        "type": "boolean",
                        "description": "Include expired assignments (default: false)",
                        "default": False,
                    },
                },
                "required": ["agent_name"],
            },
        ),
        Tool(
            name="list_hook_definitions",
            description=(
                "List available hook definitions that can be assigned to agents. "
                "Hook types include PreToolUse, PostToolUse, Stop, AgentStart, AgentComplete."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "hook_type": {
                        "type": "string",
                        "description": "Filter by hook type (PreToolUse, PostToolUse, Stop, AgentStart, AgentComplete)",
                    },
                    "active_only": {
                        "type": "boolean",
                        "description": "Only show active hooks (default: true)",
                        "default": True,
                    },
                },
            },
        ),
        Tool(
            name="health_check",
            description=(
                "Check health status of the Agents MCP server. Returns agent count, "
                "database connection status, and cache statistics. Use to verify the server is working."
            ),
            inputSchema={
                "type": "object",
                "properties": {},
            },
        ),
        # =====================================================================
        # SPAWN / LINEAGE TOOLS - Sprint 112
        # Subagent spawning with parent-child lineage tracking
        # =====================================================================
        Tool(
            name="spawn_subagent",
            description=(
                "Spawn a subagent and record lineage tracking in agents.subagent_invocations. "
                "Returns invocation_id for status updates and lineage queries. "
                "Falls back gracefully when database is unavailable."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "Name of the agent to spawn (e.g., 'developers', 'blackrod')",
                    },
                    "parent_invocation_id": {
                        "type": "string",
                        "description": "UUID of parent invocation (for nested spawns)",
                    },
                    "parent_agent_name": {
                        "type": "string",
                        "description": "Name of the agent that is spawning this subagent",
                    },
                    "task_description": {
                        "type": "string",
                        "description": "Brief description of what the subagent will do",
                    },
                    "task_code": {
                        "type": "string",
                        "description": "Story/task reference (e.g., 'STORY-112-001')",
                    },
                    "sprint_id": {
                        "type": "string",
                        "description": "Sprint context (e.g., '112')",
                    },
                    "session_id": {
                        "type": "string",
                        "description": "Claude Code session ID for grouping",
                    },
                    "agent_type": {
                        "type": "string",
                        "description": "Type of agent (default: 'subagent')",
                        "default": "subagent",
                    },
                },
                "required": ["agent_name"],
            },
        ),
        Tool(
            name="update_subagent_status",
            description=(
                "Update the status of a spawned subagent invocation. Use after a subagent completes or fails its task."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "invocation_id": {
                        "type": "string",
                        "description": "UUID of the invocation to update (from spawn_subagent response)",
                    },
                    "status": {
                        "type": "string",
                        "description": "New status for the subagent",
                        "enum": ["running", "completed", "failed"],
                    },
                    "result_summary": {
                        "type": "string",
                        "description": "Brief summary of what the subagent accomplished",
                    },
                    "error_message": {
                        "type": "string",
                        "description": "Error message if status is 'failed'",
                    },
                },
                "required": ["invocation_id", "status"],
            },
        ),
        Tool(
            name="get_subagent_lineage",
            description=(
                "Get the lineage tree for a spawned subagent, showing ancestors and descendants. "
                "Uses recursive CTE to traverse the parent-child tree. "
                "Requires database connection."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "invocation_id": {
                        "type": "string",
                        "description": "UUID of the invocation to query lineage for",
                    },
                    "include_descendants": {
                        "type": "boolean",
                        "description": "Include child invocations in the tree (default: false)",
                        "default": False,
                    },
                },
                "required": ["invocation_id"],
            },
        ),
        # ========== Sentinel Tools (Sprint 105-0) ==========
        Tool(
            name="sentinel_list_observations",
            description=(
                "List sentinel observations with optional filters. "
                "Observations track agent spawns, despawns, invocations, errors, etc."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "observation_type": {
                        "type": "string",
                        "description": "Filter by type: spawn, despawn, invoke, complete, error, retry",
                        "enum": ["spawn", "despawn", "invoke", "complete", "error", "retry"],
                    },
                    "subject_type": {
                        "type": "string",
                        "description": "Filter by subject type: agent, engine, pipeline, sprint",
                        "enum": ["agent", "engine", "pipeline", "sprint"],
                    },
                    "subject_id": {
                        "type": "string",
                        "description": "Filter by specific subject ID (e.g. agent name)",
                    },
                    "severity": {
                        "type": "string",
                        "description": "Filter by severity: INFO, WARNING, ALERT, CRITICAL",
                        "enum": ["INFO", "WARNING", "ALERT", "CRITICAL"],
                    },
                    "hours_back": {
                        "type": "integer",
                        "description": "How many hours back to query (default: 24)",
                        "default": 24,
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum records to return (default: 50)",
                        "default": 50,
                    },
                },
            },
        ),
        Tool(
            name="sentinel_log_observation",
            description=("Log a new observation to the sentinel system. Use this to record agent lifecycle events."),
            inputSchema={
                "type": "object",
                "properties": {
                    "observation_type": {
                        "type": "string",
                        "description": "Type of observation: spawn, despawn, invoke, complete, error, retry",
                        "enum": ["spawn", "despawn", "invoke", "complete", "error", "retry"],
                    },
                    "subject_type": {
                        "type": "string",
                        "description": "What is being observed: agent, engine, pipeline, sprint",
                        "enum": ["agent", "engine", "pipeline", "sprint"],
                    },
                    "subject_id": {
                        "type": "string",
                        "description": "ID of the subject (e.g. agent name, engine code)",
                    },
                    "severity": {
                        "type": "string",
                        "description": "Severity level (default: INFO)",
                        "enum": ["INFO", "WARNING", "ALERT", "CRITICAL"],
                        "default": "INFO",
                    },
                    "details": {
                        "type": "object",
                        "description": "Additional details as JSON object",
                    },
                },
                "required": ["observation_type", "subject_type", "subject_id"],
            },
        ),
        Tool(
            name="sentinel_raise_alert",
            description=(
                "Raise an alert in the sentinel system. "
                "Alerts indicate conditions that may require attention or intervention."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "alert_type": {
                        "type": "string",
                        "description": "Type of alert to raise",
                        "enum": [
                            "agent_drift",
                            "agent_orphan",
                            "agent_loop",
                            "calibration_poor",
                            "prediction_miss",
                            "pipeline_stall",
                            "engine_fail",
                            "sprint_overrun",
                            "boundary_breach",
                            "metric_gaming",
                        ],
                    },
                    "severity": {
                        "type": "string",
                        "description": "Alert severity (default: WARNING)",
                        "enum": ["INFO", "WARNING", "ALERT", "CRITICAL"],
                        "default": "WARNING",
                    },
                    "subject_id": {
                        "type": "string",
                        "description": "ID of the subject causing the alert",
                    },
                    "message": {
                        "type": "string",
                        "description": "Human-readable alert message",
                    },
                    "details": {
                        "type": "object",
                        "description": "Additional details as JSON object",
                    },
                },
                "required": ["alert_type", "subject_id"],
            },
        ),
        Tool(
            name="sentinel_get_alerts",
            description=(
                "Query alerts from the sentinel system. By default returns unresolved alerts from the last 72 hours."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "alert_type": {
                        "type": "string",
                        "description": "Filter by alert type",
                    },
                    "severity": {
                        "type": "string",
                        "description": "Filter by severity",
                        "enum": ["INFO", "WARNING", "ALERT", "CRITICAL"],
                    },
                    "unresolved_only": {
                        "type": "boolean",
                        "description": "Only show unresolved alerts (default: true)",
                        "default": True,
                    },
                    "hours_back": {
                        "type": "integer",
                        "description": "How many hours back to query (default: 72)",
                        "default": 72,
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum records to return (default: 50)",
                        "default": 50,
                    },
                },
            },
        ),
        Tool(
            name="sentinel_resolve_alert",
            description="Resolve an open alert in the sentinel system.",
            inputSchema={
                "type": "object",
                "properties": {
                    "alert_id": {
                        "type": "integer",
                        "description": "ID of the alert to resolve",
                    },
                    "resolved_by": {
                        "type": "string",
                        "description": "Who is resolving the alert (agent name or user)",
                        "default": "system",
                    },
                    "resolution_notes": {
                        "type": "string",
                        "description": "Notes about how the alert was resolved",
                    },
                },
                "required": ["alert_id"],
            },
        ),
        Tool(
            name="sentinel_get_calibration_stats",
            description=(
                "Get calibration statistics for an agent from sentinel BLOB records. "
                "Returns Brier score statistics and rating."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "agent_name": {
                        "type": "string",
                        "description": "Agent name to get calibration stats for",
                    },
                    "sprint_id": {
                        "type": "integer",
                        "description": "Optional: filter to specific sprint",
                    },
                    "limit": {
                        "type": "integer",
                        "description": "Maximum BLOB records to analyze (default: 20)",
                        "default": 20,
                    },
                },
                "required": ["agent_name"],
            },
        ),
        # ========== Cartographer Congruence Tools (Sprint 113) ==========
        Tool(
            name="validate_blob_congruence",
            description=(
                "Run cartographer congruence validation (L1-L3) on BLOB data. "
                "Checks file existence (L1), schema validity (L2), and DB row integrity (L3). "
                "Returns a congruence score from 0.0 to 1.0 with detailed failure list."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "levels": {
                        "type": "array",
                        "items": {"type": "integer"},
                        "description": "Validation levels to run (1=files, 2=schema, 3=DB). Default: [1,2,3]",
                    },
                    "include_blob_integrity": {
                        "type": "boolean",
                        "description": "Whether to use integrated BLOB integrity check. Default: false",
                    },
                    "blob_data": {
                        "type": "object",
                        "description": (
                            "BLOB/Outcome data with 'outputs_produced' (list of file paths) "
                            "and optional 'db_claims' (list of {table, expected_count, condition})."
                        ),
                        "properties": {
                            "outputs_produced": {
                                "type": "array",
                                "items": {"type": "string"},
                                "description": "List of file paths claimed as outputs",
                            },
                            "db_claims": {
                                "type": "array",
                                "items": {"type": "object"},
                                "description": "List of DB row count claims",
                            },
                        },
                    },
                    "base_path": {
                        "type": "string",
                        "description": "Base directory for file path resolution. Default: repo root.",
                    },
                },
                "required": [],
            },
        ),
        # ========== Crystallizer Tools (Sprint 113 - L0-006) ==========
        Tool(
            name="run_crystallizer_scan",
            description=(
                "Scan execution log entries for repeated resolution patterns. "
                "Upserts pattern counts to DB and crystallizes patterns exceeding the threshold."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "log_entries": {
                        "type": "array",
                        "items": {"type": "object"},
                        "description": "List of log entry objects. Each must have 'resolution_text' key.",
                    },
                    "threshold": {
                        "type": "integer",
                        "description": "Occurrence count to trigger crystallization. Default: 5",
                    },
                    "dry_run": {
                        "type": "boolean",
                        "description": "If true, detect patterns but don't write to DB. Default: false",
                    },
                },
                "required": ["log_entries"],
            },
        ),
        Tool(
            name="get_crystallized_constants",
            description="Fetch all crystallized resolution patterns (patterns that exceeded the occurrence threshold).",
            inputSchema={
                "type": "object",
                "properties": {},
                "required": [],
            },
        ),
        # ========== BLOB Health Check (Sprint 113-0 - STORY-113-0-001) ==========
        Tool(
            name="blob_health_check",
            description=(
                "Run diagnostic health checks for BLOB tracking infrastructure. "
                "Checks PostgreSQL reachability, sdlc database access, and "
                "agents.evaluations_sprints table existence. Returns structured JSON "
                "with pass/fail per check and actionable troubleshooting steps. "
                "Use this when BLOB tools (submit_commitment/submit_outcome) silently fail."
            ),
            inputSchema={
                "type": "object",
                "properties": {},
                "required": [],
            },
        ),
        # ========== Autoskill Structural Compliance (Sprint 200) ==========
        Tool(
            name="autoskill_check_structural_compliance",
            description=(
                "Scan Python files for Rule 002 header compliance (structural_compliance signal). "
                "Checks that each .py file starts with a triple-quote YAML header containing "
                "required fields: title, file_name, file_location, status, invariance_level, "
                "logic_system, substrate. Returns a compliance report with non-compliant files "
                "and missing fields. Use during autoskill session analysis or pre-commit checks."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "paths": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": (
                            "List of relative file paths to check "
                            "(e.g. ['backend/main.py', 'anomalon_kernel/engines/gateway.py'])"
                        ),
                    },
                    "directory": {
                        "type": "string",
                        "description": (
                            "Relative directory to scan recursively for *.py files "
                            "(e.g. 'anomalon_kernel/'). Max 500 files."
                        ),
                    },
                    "include_compliant": {
                        "type": "boolean",
                        "description": "If true, include passing files in the report (default: false)",
                        "default": False,
                    },
                },
                "required": [],
            },
        ),
        # ========== Crystallization (Sprint 148) ==========
        Tool(
            name="crystallize_scan",
            description=(
                "Scan EventSpine for mature Lambda kernels that have crossed crystallization thresholds. "
                "Returns AbstractionCandidate objects sorted by touch_count. Use to identify prototypes "
                "ready for lifting into Sovereign Engines."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "prototype_threshold": {
                        "type": "integer",
                        "description": "Minimum touch_count for prototype status. Default: 10",
                    },
                    "mature_threshold": {
                        "type": "integer",
                        "description": "Minimum touch_count for mature status. Default: 100",
                    },
                    "dry_run": {
                        "type": "boolean",
                        "description": "If true, scan but don't attempt lifts. Default: false",
                    },
                },
                "required": [],
            },
        ),
        Tool(
            name="crystallize_lift",
            description=(
                "Prototype / placeholder endpoint for lifting a mature Lambda prototype into a Sovereign Engine "
                "with DDD structure. Currently runs in deferred/dry-run mode via CrystallizationWatchdog.lift() "
                "and always returns an error/deferred result, without generating domain VOs, engine modules, tests, "
                "or a successful EvolutionOutcome. Use this as a planning/probing hook only until full lift "
                "implementation is available."
            ),
            inputSchema={
                "type": "object",
                "properties": {
                    "lambda_id": {
                        "type": "string",
                        "description": "Lambda kernel ID (e.g., 'Lambda_151', 'news_scraper_alpha')",
                    },
                    "touch_count": {
                        "type": "integer",
                        "description": "Current touch_count (number of invocations)",
                    },
                    "file_path": {
                        "type": "string",
                        "description": "Path to prototype source file",
                    },
                    "dry_run": {
                        "type": "boolean",
                        "description": "If true, plan lift but don't generate code. Default: false",
                    },
                },
                "required": ["lambda_id", "touch_count", "file_path"],
            },
        ),
    ]
