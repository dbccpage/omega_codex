"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Agents MCP Server Package.

Provides MCP (Model Context Protocol) tools for agent discovery, management,
skill handling, metrics recording, and skill assignments.

Module structure:
- config.py: Path constants, environment variables, security patterns
- database.py: Connection management and common DB operations
- agents.py: Agent discovery, indexing, search, skill integration
- skills.py: Skill package management, template rendering, scaffolding
- server.py: MCP server setup, tool definitions, request routing
"""

from .agent_registry import (
    AGENT_INDEX,
    AgentIndex,
    AgentMetadata,
    AgentValidationError,
    build_index,
    build_merged_index,
    format_skills_for_injection,
    get_agent_skills_from_db,
    initialize_agent_index,
    log_invocation,
    parse_agent_file,
    refresh_agent_index,
    search_agents,
    validate_agent_frontmatter,
    validate_all_agent_files,
)
from .config import (
    AGENTS_ROOT,
    DB_HOST,
    DB_NAME,
    DB_PASSWORD,
    DB_PORT,
    DB_USER,
    DENIED_WRITE_PATTERNS,
    REPO_ROOT,
    RESULTS_FILE,
    SKILLS_ROOT,
    VALID_PROFICIENCIES,
)
from .database import (
    get_agent_id,
    get_db_connection,
    is_database_available,
    skill_exists,
)
from .skills import (
    get_skill_package,
    list_skill_packages,
    log_scaffold_invocation,
    parse_skill_frontmatter,
    render_skill_template,
    scaffold_skill_files,
    validate_write_path,
)

__all__ = [
    # Config
    "AGENTS_ROOT",
    "DB_HOST",
    "DB_NAME",
    "DB_PASSWORD",
    "DB_PORT",
    "DB_USER",
    "DENIED_WRITE_PATTERNS",
    "REPO_ROOT",
    "RESULTS_FILE",
    "SKILLS_ROOT",
    "VALID_PROFICIENCIES",
    # Database
    "get_agent_id",
    "get_db_connection",
    "is_database_available",
    "skill_exists",
    # Agents
    "AGENT_INDEX",
    "AgentIndex",
    "AgentMetadata",
    "build_index",
    "format_skills_for_injection",
    "get_agent_skills_from_db",
    "log_invocation",
    "parse_agent_file",
    "search_agents",
    # Skills
    "get_skill_package",
    "list_skill_packages",
    "log_scaffold_invocation",
    "parse_skill_frontmatter",
    "render_skill_template",
    "scaffold_skill_files",
    "validate_write_path",
]
