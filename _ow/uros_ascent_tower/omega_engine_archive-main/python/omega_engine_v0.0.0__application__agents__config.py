"""
--- yaml
title: config
file_name: config.py
file_location: ~/anomalon/anomalon_kernel/application/agents/config.py
status: Mature
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Configuration module for agents server.

Centralizes path constants, environment variables, and security patterns.
"""

import os
from pathlib import Path
from typing import Final

from anomalon_kernel.infrastructure.configuration.loader import KERNEL_ROOT

# Derived path constants — KERNEL_ROOT is the single source
REPO_ROOT = KERNEL_ROOT.parent
AGENTS_ROOT = KERNEL_ROOT / ".agents"
CLAUDE_AGENTS_ROOT = REPO_ROOT / ".claude" / "agents"

# Knowledge store — delegate to central config for YAML-backed paths
KNOWLEDGE_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge"
RESULTS_FILE = KNOWLEDGE_DIR / "invocation_results.jsonl"

# Event Spine file-based event log
EVENTS_DIR = KNOWLEDGE_DIR
EVENTS_FILE = KNOWLEDGE_DIR / "events.jsonl"

# Skill stores
SKILLS_ROOT = REPO_ROOT / ".claude" / "skills"
MCP_SKILLS_ROOT = KERNEL_ROOT / ".skills"
KERNEL_SKILLS_ROOT = KERNEL_ROOT / "skills"
DOT_SKILLS_ROOT = KERNEL_ROOT / ".skills"

SKILL_ROOTS_ORDERED: Final[tuple[Path, ...]] = (
    KERNEL_SKILLS_ROOT,
    DOT_SKILLS_ROOT,
    SKILLS_ROOT,
    MCP_SKILLS_ROOT,
)

# Sprint artifacts
SPRINTS_ROOT = KERNEL_ROOT / ".sprints"

# Substrate directories
PROMPTS_ROOT = KERNEL_ROOT / ".prompts"
WORKFLOWS_ROOT = KERNEL_ROOT / ".workflows"
CANON_ROOT = KERNEL_ROOT / ".canon"
RULES_ROOT = KERNEL_ROOT / ".rules"

# Workflow configs
WORKFLOW_CONFIG_ROOT = KERNEL_ROOT / "application" / "workflows" / "configs"

# NOTE: SKILL_PROFILES_ROOT removed in Sprint 017G
# Skills are now managed via database (agents.skills table)
# The MCP_SKILLS_ROOT provides file-based skill definitions for agent workflows

# Database configuration from environment
DB_HOST = os.getenv("PG_HOST", "localhost")
DB_PORT = os.getenv("PG_PORT", "5432")
DB_NAME = os.getenv("PG_DB", "sdlc")
DB_USER = os.getenv("PG_USER", "postgres")
DB_PASSWORD = os.getenv("PG_PASSWORD", "password")

# Orchestration database (workflow engine tables); Sprint 137
ORCHESTRATION_DB = os.getenv("ORCHESTRATION_DB", "orchestration")

# Connection pool configuration (STORY-024-004: Scaled for 1000-agent swarms)
# For 1000 concurrent agents, need larger pool. Rule of thumb: max_size >= expected_concurrency / 10
POOL_MAX_SIZE = int(os.getenv("POOL_MAX_SIZE", "100"))  # Was 50, scaled to 100
POOL_MIN_SIZE = int(os.getenv("POOL_MIN_SIZE", "10"))  # Was 1, warmed up to 10

# Security: Denied write patterns for scaffold operations (glob format for fnmatch)
DENIED_WRITE_PATTERNS = [
    # Sensitive directories
    "**/.git/**",
    "*.env*",
    ".env",
    "**/node_modules/**",
    "**/__pycache__/**",
    "**/.venv/**",
    "**/venv/**",
    # Common sensitive files
    "**/.ssh/**",
    "**/.aws/**",
    "**/.kube/**",
    "*credentials*",
    "*secrets.yaml",
    "*secrets.yml",
    "*secret.yaml",
    "*secret.yml",
    "*.pem",
    "*.key",
    # System files
    "*/etc/*",
    "*/var/*",
    "*/usr/*",
]

# Valid proficiency levels for skill assignments
VALID_PROFICIENCIES = ["basic", "intermediate", "advanced", "expert"]

# =============================================================================
# Authentication Configuration (DEBT-001)
# =============================================================================

# API Key for MCP server authentication
# When set, all tool calls must include this key via the _api_key argument
# Leave unset to disable authentication (development mode)
MCP_API_KEY = os.getenv("MCP_API_KEY", None)

# Whether authentication is required
# When True and MCP_API_KEY is set, all tool calls require authentication
# Default: True if MCP_API_KEY is set
MCP_AUTH_REQUIRED = os.getenv("MCP_AUTH_REQUIRED", "true").lower() == "true" and MCP_API_KEY is not None

# Tools that bypass authentication (read-only discovery tools)
# These tools are safe to call without authentication
AUTH_EXEMPT_TOOLS = {
    "list_agents",  # Read-only agent listing
    "find_expert",  # Read-only agent search
    "skills_list",  # Read-only skill listing
}
