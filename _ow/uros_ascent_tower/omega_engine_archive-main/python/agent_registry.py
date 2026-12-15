"""
--- yaml
title: agents
file_name: agents.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Agent management module for agents server.

Handles agent discovery, indexing, search, and skill integration.
"""

import json
import logging
import re
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any

import yaml

from .config import AGENTS_ROOT, CLAUDE_AGENTS_ROOT, RESULTS_FILE
from .database import is_database_available

logger = logging.getLogger(__name__)

# Structured logger for SEQ-friendly events (agent_parse_failed, agent_index_built)
try:
    import structlog

    _structlog: Any = structlog.get_logger()
except ImportError:
    _structlog = None


class AgentValidationError(ValueError):
    """Raised when agent YAML frontmatter fails validation."""

    def __init__(self, file_path: str, missing_fields: list[str], message: str = ""):
        self.file_path = file_path
        self.missing_fields = missing_fields
        if not message:
            message = f"Agent file '{file_path}' missing required fields: {', '.join(missing_fields)}"
        super().__init__(message)


# Required fields for agent YAML frontmatter
REQUIRED_AGENT_FIELDS = ["name", "description"]


@dataclass
class AgentMetadata:
    """Parsed agent frontmatter."""

    name: str
    description: str
    tools: list[str]
    model_tier: int
    level: str
    reports_to: str
    version: str = ""
    capability_bitmap: str = ""
    tool_bitmap: str = ""
    skill_bitmap: str = ""
    file_path: str = ""
    levels_available: list[str] = field(default_factory=list)
    specialties_available: list[str] = field(default_factory=list)


@dataclass
class AgentIndex:
    """In-memory index of all agents."""

    agents: dict[str, AgentMetadata] = field(default_factory=dict)
    keywords: dict[str, list[str]] = field(default_factory=dict)  # keyword -> [agent_names]


def validate_agent_frontmatter(frontmatter: dict[str, Any], file_path: Path, strict: bool = False) -> list[str]:
    """Validate agent YAML frontmatter has required fields.

    Args:
        frontmatter: Parsed YAML frontmatter dictionary.
        file_path: Path to the agent file (for error messages).
        strict: If True, raise AgentValidationError. If False, return list of missing fields.

    Returns:
        List of missing required field names (empty if valid).

    Raises:
        AgentValidationError: If strict=True and validation fails.
    """
    missing: list[str] = []
    for field_name in REQUIRED_AGENT_FIELDS:
        value = frontmatter.get(field_name)
        if value is None or (isinstance(value, str) and not value.strip()):
            missing.append(field_name)

    if strict and missing:
        raise AgentValidationError(str(file_path), missing)

    return missing


def parse_agent_file(file_path: Path, validate: bool = True, strict: bool = False) -> tuple[AgentMetadata, str]:
    """Parse an agent markdown file into metadata and prompt content.

    Args:
        file_path: Path to the agent markdown file.
        validate: If True, validate required fields are present.
        strict: If True and validate=True, raise AgentValidationError on missing fields.

    Returns:
        Tuple of (AgentMetadata, body_content).

    Raises:
        ValueError: If file has no YAML frontmatter or YAML is malformed.
        AgentValidationError: If strict=True and required fields are missing.
    """
    content = file_path.read_text(encoding="utf-8")

    # Extract YAML frontmatter
    match = re.match(r"^---\n(.+?)\n---\n(.*)$", content, re.DOTALL)
    if not match:
        raise ValueError(f"No frontmatter in {file_path}")

    try:
        frontmatter = yaml.safe_load(match.group(1))
    except yaml.YAMLError as e:
        raise ValueError(f"Malformed YAML in {file_path}: {e}") from e

    if frontmatter is None:
        raise ValueError(f"Empty frontmatter in {file_path}")

    fm: dict[str, Any] = frontmatter
    body = match.group(2).strip()

    # Validate required fields
    if validate:
        missing = validate_agent_frontmatter(fm, file_path, strict=strict)
        if missing and not strict:
            logger.warning(
                "Agent file %s missing required fields: %s",
                file_path.name,
                ", ".join(missing),
            )

    metadata = AgentMetadata(
        name=fm.get("name", ""),
        description=fm.get("description", ""),
        tools=[str(x) for x in (fm.get("tools") or [])],
        model_tier=int(fm.get("model_tier", 5)),
        level=str(fm.get("level", "")),
        reports_to=str(fm.get("reports_to", "")),
        version=str(fm.get("version", "")),
        capability_bitmap=str(fm.get("capability_bitmap", "")),
        tool_bitmap=str(fm.get("tool_bitmap", "")),
        skill_bitmap=str(fm.get("skill_bitmap", "")),
        file_path=str(file_path),
        levels_available=[str(x) for x in (fm.get("levels_available") or [])],
        specialties_available=[str(x) for x in (fm.get("specialties_available") or [])],
    )

    return metadata, body


def build_index(agents_root: Path) -> AgentIndex:
    """Scan all agent files and build searchable index."""
    index = AgentIndex()

    for md_file in agents_root.rglob("*.md"):
        # Skip archived agents, README files, and schema templates
        if "_archived" in md_file.parts or "README" in md_file.name.upper() or "SCHEMA" in md_file.name.upper():
            continue

        try:
            metadata, _ = parse_agent_file(md_file)
            index.agents[metadata.name] = metadata

            # Build keyword index from name and description
            keywords: set[str] = set()
            # Split name on underscores
            keywords.update(metadata.name.lower().split("_"))
            # Split description on spaces
            keywords.update(word.lower().strip(".,()") for word in metadata.description.split())

            for kw in keywords:
                if len(kw) > 2:  # Skip short words
                    if kw not in index.keywords:
                        index.keywords[kw] = []
                    index.keywords[kw].append(metadata.name)
        except Exception as e:
            logger.warning("Failed to parse agent file %s: %s", md_file.name, e)
            if _structlog is not None:
                _structlog.warning(
                    "agent_parse_failed",
                    file=md_file.name,
                    path=str(md_file),
                    error=str(e),
                )

    return index


def build_merged_index(agent_roots: list[Path]) -> AgentIndex:
    """Scan multiple agent directories and build unified searchable index.

    Sprint 080: Supports dual agent stores (.anomalon/agents and .claude/agents).
    Later roots take precedence for duplicate agent names.

    Args:
        agent_roots: List of directories to scan for agent files.

    Returns:
        Merged AgentIndex with agents from all roots.
    """
    merged = AgentIndex()

    for root in agent_roots:
        if not root.exists():
            logger.warning("Agent root does not exist: %s", root)
            continue

        partial = build_index(root)
        # Later roots override earlier ones (Claude Code agents take precedence)
        merged.agents.update(partial.agents)

        # Merge keywords (may have duplicates, that's OK for search)
        for kw, agent_names in partial.keywords.items():
            if kw not in merged.keywords:
                merged.keywords[kw] = []
            merged.keywords[kw].extend(agent_names)

        logger.info("Indexed %d agents from %s", len(partial.agents), root)

    return merged


def search_agents(index: AgentIndex, query: str, limit: int = 5) -> list[AgentMetadata]:
    """Find agents matching a query."""
    query_words = query.lower().split()
    scores: dict[str, int] = {}

    for word in query_words:
        # Exact keyword match
        if word in index.keywords:
            for agent_name in index.keywords[word]:
                scores[agent_name] = scores.get(agent_name, 0) + 10

        # Partial match on agent names
        for agent_name, metadata in index.agents.items():
            if word in agent_name.lower():
                scores[agent_name] = scores.get(agent_name, 0) + 5
            if word in metadata.description.lower():
                scores[agent_name] = scores.get(agent_name, 0) + 3

    # Sort by score descending
    ranked = sorted(scores.items(), key=lambda x: -x[1])
    return [index.agents[name] for name, _ in ranked[:limit]]


def log_invocation(agent_name: str, task: str, result: dict[str, Any]) -> None:
    """Append invocation result to JSONL file."""
    RESULTS_FILE.parent.mkdir(parents=True, exist_ok=True)

    record = {
        "timestamp": datetime.now().isoformat(),
        "agent_name": agent_name,
        "task": task,
        "result": result,
    }

    with open(RESULTS_FILE, "a", encoding="utf-8") as f:
        f.write(json.dumps(record) + "\n")


def get_agent_skills_from_db(agent_name: str) -> list[dict[str, Any]]:
    """
    Fetch agent skills directly from database.

    Returns list of skill dicts with skill_id, skill_name, proficiency, etc.
    Used for skill injection into agent prompts.

    Args:
        agent_name: The agent name (matches agent_name column in agents.agents)
    """
    if not is_database_available():
        return []

    # Skills are now managed via filesystem (.claude/skills/), not database.
    # The skill_definitions tables were dropped. Return empty list.
    # Agent skills are injected from SKILL.md files, not from DB assignments.
    #
    # NOTE: If database skill assignments are re-enabled in the future,
    # update this query to use the correct table structure.
    logger.debug("Skill DB lookup skipped for %s (filesystem-based)", agent_name)
    return []


def format_skills_for_injection(skills: list[dict[str, Any]]) -> str:
    """Format skills list as markdown for prompt injection."""
    if not skills:
        return ""

    lines = [
        "\n## Assigned Skills\n",
        "You have access to the following skills. Use `/skill-name` to invoke them:\n",
    ]

    # Group by category
    by_category: dict[str, list[dict[str, Any]]] = {}
    for skill in skills:
        cat = skill.get("category", "general")
        if cat not in by_category:
            by_category[cat] = []
        by_category[cat].append(skill)

    for category in sorted(by_category.keys()):
        cat_skills = by_category[category]
        lines.append(f"\n### {category.title()} Skills")
        for skill in cat_skills:
            prof = skill.get("proficiency", "basic")
            lines.append(f"- **/{skill['skill_id']}** ({prof}): {skill['description']}")

    lines.append("")
    return "\n".join(lines)


# Files to skip during agent validation (not actual agent files)
AGENT_VALIDATION_SKIP_PATTERNS = [
    "README.md",
    "readme.md",
    "CHANGELOG.md",
    "changelog.md",
    "LICENSE.md",
    "license.md",
    "CONTRIBUTING.md",
    "contributing.md",
]


def validate_all_agent_files(
    agent_roots: list[Path] | None = None, strict: bool = True
) -> tuple[int, list[tuple[str, list[str]]]]:
    """Validate all agent files in the given directories.

    Sprint 086: Added for CI integration to catch malformed agent files early.

    Args:
        agent_roots: List of directories to scan. Defaults to AGENT_ROOTS.
        strict: If True, validation errors are returned. If False, only warnings logged.

    Returns:
        Tuple of (total_files_scanned, list of (file_path, missing_fields) for failures).
    """
    if agent_roots is None:
        agent_roots = [AGENTS_ROOT, CLAUDE_AGENTS_ROOT]

    total_scanned = 0
    failures: list[tuple[str, list[str]]] = []

    for root in agent_roots:
        if not root.exists():
            logger.warning("Agent root does not exist: %s", root)
            continue

        for md_file in root.rglob("*.md"):
            # Skip common non-agent files
            if md_file.name in AGENT_VALIDATION_SKIP_PATTERNS:
                continue
            total_scanned += 1
            try:
                content = md_file.read_text(encoding="utf-8")

                # Check for frontmatter
                match = re.match(r"^---\n(.+?)\n---\n(.*)$", content, re.DOTALL)
                if not match:
                    failures.append((str(md_file), ["frontmatter_missing"]))
                    continue

                try:
                    frontmatter = yaml.safe_load(match.group(1))
                except yaml.YAMLError as e:
                    failures.append((str(md_file), [f"yaml_error: {e}"]))
                    continue

                if frontmatter is None:
                    failures.append((str(md_file), ["frontmatter_empty"]))
                    continue

                missing = validate_agent_frontmatter(frontmatter, md_file, strict=False)
                if missing:
                    failures.append((str(md_file), missing))

            except Exception as e:
                failures.append((str(md_file), [f"read_error: {e}"]))

    return total_scanned, failures


# Agent roots to index (Sprint 108: .anomalon/agents primary, .claude/agents secondary)
AGENT_ROOTS = [AGENTS_ROOT, CLAUDE_AGENTS_ROOT]


# Initialize index at module load
def initialize_agent_index() -> AgentIndex:
    """Build the agent index from all configured agent directories.

    Sprint 080: Now indexes both .anomalon/agents and .claude/agents.
    Claude Code agents take precedence for duplicate names.
    """
    logger.info("Building agent index from %d directories...", len(AGENT_ROOTS))
    index = build_merged_index(AGENT_ROOTS)
    logger.info("Indexed %d agents with %d keywords", len(index.agents), len(index.keywords))
    if _structlog is not None:
        _structlog.info(
            "agent_index_built",
            agent_count=len(index.agents),
            keyword_count=len(index.keywords),
            roots=[str(r) for r in AGENT_ROOTS],
        )
    return index


# Global mutable index - can be refreshed
AGENT_INDEX = initialize_agent_index()


def refresh_agent_index() -> tuple[int, int, list[str]]:
    """
    Rebuild the agent index from filesystem.

    Note: This function mutates the existing AGENT_INDEX object in-place
    rather than replacing it. This ensures all modules that imported
    AGENT_INDEX see the updated data (Python import binding issue).

    Sprint 080: Now refreshes from all configured agent roots.

    Returns:
        Tuple of (agent_count, keyword_count, new_agents_list)
    """
    old_agents = set(AGENT_INDEX.agents.keys())

    logger.info("Refreshing agent index from %d directories...", len(AGENT_ROOTS))
    new_index = build_merged_index(AGENT_ROOTS)

    # Mutate existing object in-place to update all importers
    # (replacing the object would only update this module's binding)
    AGENT_INDEX.agents.clear()
    AGENT_INDEX.agents.update(new_index.agents)
    AGENT_INDEX.keywords.clear()
    AGENT_INDEX.keywords.update(new_index.keywords)

    new_agents = set(AGENT_INDEX.agents.keys())
    added = list(new_agents - old_agents)
    removed = list(old_agents - new_agents)

    logger.info(
        "Index refreshed: %d agents, %d keywords. Added: %s, Removed: %s",
        len(AGENT_INDEX.agents),
        len(AGENT_INDEX.keywords),
        added or "none",
        removed or "none",
    )

    return len(AGENT_INDEX.agents), len(AGENT_INDEX.keywords), added
