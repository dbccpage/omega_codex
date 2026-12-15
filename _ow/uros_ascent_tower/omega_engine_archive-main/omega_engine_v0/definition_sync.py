"""
--- yaml
title: definition_sync
file_name: definition_sync.py
file_location: ~/anomalon/anomalon_kernel/agents/sync/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Filesystem-to-database synchronization for Definition Parity.

Sprint 030 - STORY-030-004/005: Sync agents and skills from filesystem to database.

This module parses .claude/agents/*.md and .claude/skills/*/SKILL.md files,
computes content hashes, and upserts to the database.
"""

import hashlib
import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, Any

import asyncpg  # type: ignore[import-untyped]
import yaml  # type: ignore[import-untyped]

if TYPE_CHECKING:
    pass


@dataclass
class SyncResult:
    """Result of a sync operation."""

    entity_type: str
    created: int = 0
    updated: int = 0
    unchanged: int = 0
    errors: list[str] = field(default_factory=list)

    @property
    def total(self) -> int:
        return self.created + self.updated + self.unchanged

    def __str__(self) -> str:
        return f"{self.entity_type}: {self.created} created, {self.updated} updated, {self.unchanged} unchanged"


def compute_hash(content: str) -> str:
    """Compute SHA256 hash of content."""
    return hashlib.sha256(content.encode("utf-8")).hexdigest()


def parse_yaml_frontmatter(content: str) -> tuple[dict[str, Any], str]:
    """Extract YAML frontmatter from markdown content.

    Returns (frontmatter_dict, body_markdown).
    """
    frontmatter: dict[str, Any] = {}
    body = content

    # Check for YAML frontmatter (starts with ---)
    if content.startswith("---"):
        parts = content.split("---", 2)
        if len(parts) >= 3:
            try:
                frontmatter = yaml.safe_load(parts[1]) or {}
                body = parts[2].strip()
            except yaml.YAMLError:
                pass

    return frontmatter, body


def extract_agent_metadata(content: str, filepath: Path) -> dict[str, Any]:
    """Extract agent metadata from markdown content.

    Parses both YAML frontmatter and inline patterns like:
    - # Agent: name
    - **Reports To**: X
    - Tools available: ...
    """
    frontmatter, body = parse_yaml_frontmatter(content)

    # Extract from inline patterns
    name_match = re.search(r"^#\s*Agent:\s*(\w+)", body, re.MULTILINE)
    name = frontmatter.get("name") or (name_match.group(1) if name_match else None)
    if not name:
        # Use filename as fallback
        name = filepath.stem.replace("_", "-")

    # Extract description from first paragraph or frontmatter
    description = frontmatter.get("description", "")
    if not description:
        # Try to get first substantial paragraph
        paragraphs = [p.strip() for p in body.split("\n\n") if p.strip()]
        for p in paragraphs:
            if not p.startswith("#") and len(p) > 20:
                description = p[:500]
                break

    # Extract reports_to
    reports_match = re.search(r"\*\*Reports\s*To\*\*:\s*(.+)", body, re.IGNORECASE)
    reports_to = frontmatter.get("reports_to") or (reports_match.group(1).strip() if reports_match else None)

    # Extract tools (from frontmatter or inline)
    tools = frontmatter.get("tools", [])
    # Ensure tools is always a list
    if isinstance(tools, str):
        tools = [t.strip() for t in tools.split(",")]
    if not tools:
        tools_match = re.search(r"(?:Tools?|Capabilities?):\s*\[?([^\]\n]+)\]?", body, re.IGNORECASE)
        if tools_match:
            tools = [t.strip() for t in tools_match.group(1).split(",")]
    # Final safety check - ensure list
    if not isinstance(tools, list):
        tools = []

    # Extract model preference
    model = frontmatter.get("model", "sonnet")
    if model not in ("haiku", "sonnet", "opus"):
        model = "sonnet"

    return {
        "name": name,
        "description": description or f"Agent: {name}",
        "tools": tools,
        "model": model,
        "body_markdown": body,
        "body_version": frontmatter.get("version"),
        "reports_to": reports_to,
        "hierarchy_path": frontmatter.get("hierarchy_path"),
        "filesystem_path": str(filepath),
        "filesystem_hash": compute_hash(content),
    }


def extract_skill_metadata(skill_dir: Path) -> dict[str, Any] | None:
    """Extract skill metadata from a skill directory.

    Looks for SKILL.md or skill.md in the directory.
    """
    # Find SKILL.md (case-insensitive)
    skill_file = None
    for candidate in ["SKILL.md", "skill.md", "Skill.md"]:
        if (skill_dir / candidate).exists():
            skill_file = skill_dir / candidate
            break

    if not skill_file:
        return None

    content = skill_file.read_text(encoding="utf-8")
    frontmatter, body = parse_yaml_frontmatter(content)

    # Compute hash of entire skill folder
    folder_hash = compute_folder_hash(skill_dir)

    # Extract name/slug
    slug = skill_dir.name
    name = frontmatter.get("name", slug)

    # Extract description
    description = frontmatter.get("description", "")
    if not description:
        # First line after # heading
        heading_match = re.search(r"^#\s+(.+)$", body, re.MULTILINE)
        if heading_match:
            description = heading_match.group(1)
        else:
            description = f"Skill: {name}"

    # Extract trigger phrases
    trigger_phrases = frontmatter.get("triggers", [])
    if not trigger_phrases:
        # Look for "Trigger phrases:" section
        triggers_match = re.search(r"Trigger\s*phrases?:?\s*\n((?:\s*-\s*.+\n?)+)", body, re.IGNORECASE)
        if triggers_match:
            trigger_phrases = [
                line.strip("- \t") for line in triggers_match.group(1).strip().split("\n") if line.strip()
            ]

    # Find templates
    templates_dir = skill_dir / "templates"
    templates = []
    if templates_dir.exists():
        templates = [f.name for f in templates_dir.glob("*.j2")]

    # Check if user-invocable (from frontmatter or content pattern)
    is_user_invocable = frontmatter.get("user-invocable", None)
    if is_user_invocable is None:
        is_user_invocable = bool(re.search(r"Usage:?\s*\n.*`?/", body, re.IGNORECASE | re.DOTALL))

    # Extract specialties from frontmatter (for faculty agents)
    specialties = frontmatter.get("specialties", None)

    # Extract shared_refs from frontmatter
    shared_refs = frontmatter.get("shared_refs", None)

    # Determine skill_type and parent_skill based on naming conventions
    skill_type, parent_skill = _infer_skill_hierarchy(name, slug)

    return {
        "slug": slug,
        "name": name,
        "description": description[:500],
        "trigger_phrases": trigger_phrases,
        "templates": templates,
        "is_user_invocable": is_user_invocable,
        "specialties": specialties,
        "shared_refs": shared_refs,
        "skill_type": skill_type,
        "parent_skill": parent_skill,
        "filesystem_path": str(skill_dir),
        "folder_hash": folder_hash,
    }


def _infer_skill_hierarchy(name: str, slug: str) -> tuple[str | None, str | None]:
    """Infer skill_type and parent_skill from naming conventions.

    Returns (skill_type, parent_skill).
    """
    # Router skills
    if name.endswith("-router") or slug.endswith("-router"):
        # cs-router -> parent is cs_faculty
        prefix = name.replace("-router", "")
        parent = f"{prefix}_faculty" if prefix else None
        return "router", parent

    # Faculty skills
    if name.endswith("_faculty") or slug.endswith("_faculty"):
        return "faculty", None

    # Specialty skills (hyphenated prefix matching a faculty)
    faculty_prefixes = {
        "cs": "cs_faculty",
        "math": "mathematics_faculty",
        "physics": "physics_faculty",
        "philosophy": "philosophy_faculty",
        "history": "history_faculty",
        "ir": "ir_faculty",
        "psychology": "psychology_faculty",
        "sociology": "sociology_faculty",
        "anthropology": "anthropology_faculty",
        "rhetoric": "rhetoric_faculty",
        "religious-studies": "religious_studies_faculty",
        "security": "security_faculty",
        "epistemics": "epistemics_faculty",
        "mind": "mind_faculty",
        "neuroscience": "neuroscience_faculty",
        "stem": "stem_faculty",
    }

    for prefix, faculty in faculty_prefixes.items():
        if name.startswith(f"{prefix}-") or slug.startswith(f"{prefix}-"):
            return "specialty", faculty

    # Default to standalone
    return "standalone", None


def compute_folder_hash(folder: Path) -> str:
    """Compute hash of all files in a folder."""
    hasher = hashlib.sha256()

    # Sort files for deterministic hash
    files = sorted(folder.rglob("*"))
    for f in files:
        if f.is_file():
            hasher.update(f.name.encode())
            hasher.update(f.read_bytes())

    return hasher.hexdigest()


class AgentDefinitionSyncer:
    """Sync agent definitions from filesystem to database."""

    def __init__(self, pool: asyncpg.Pool, agents_dir: Path):
        self.pool = pool
        self.agents_dir = agents_dir

    async def sync(self, dry_run: bool = False) -> SyncResult:
        """Sync all agents from filesystem to database."""
        result = SyncResult(entity_type="agents")

        if not self.agents_dir.exists():
            result.errors.append(f"Agents directory not found: {self.agents_dir}")
            return result

        # Find all agent markdown files
        agent_files = list(self.agents_dir.glob("*.md"))

        async with self.pool.acquire() as conn:
            for filepath in agent_files:
                try:
                    content = filepath.read_text(encoding="utf-8")
                    metadata = extract_agent_metadata(content, filepath)

                    if dry_run:
                        # Just check if exists
                        exists = await conn.fetchval(
                            "SELECT EXISTS(SELECT 1 FROM agents.agent_definitions WHERE name = $1)",
                            metadata["name"],
                        )
                        if exists:
                            result.unchanged += 1
                        else:
                            result.created += 1
                        continue

                    # Check existing hash
                    existing = await conn.fetchrow(
                        "SELECT filesystem_hash FROM agents.agent_definitions WHERE name = $1",
                        metadata["name"],
                    )

                    if existing:
                        if existing["filesystem_hash"] == metadata["filesystem_hash"]:
                            result.unchanged += 1
                            continue

                        # Update existing
                        await conn.execute(
                            """
                            UPDATE agents.agent_definitions SET
                                description = $2,
                                tools = $3,
                                model = $4,
                                body_markdown = $5,
                                body_version = $6,
                                reports_to = $7,
                                hierarchy_path = $8,
                                filesystem_path = $9,
                                filesystem_hash = $10,
                                last_synced_at = now(),
                                updated_at = now()
                            WHERE name = $1
                            """,
                            metadata["name"],
                            metadata["description"],
                            metadata["tools"],
                            metadata["model"],
                            metadata["body_markdown"],
                            metadata["body_version"],
                            metadata["reports_to"],
                            metadata["hierarchy_path"],
                            metadata["filesystem_path"],
                            metadata["filesystem_hash"],
                        )
                        result.updated += 1
                    else:
                        # Insert new
                        await conn.execute(
                            """
                            INSERT INTO agents.agent_definitions
                            (name, description, tools, model, body_markdown, body_version,
                             reports_to, hierarchy_path, filesystem_path, filesystem_hash, last_synced_at)
                            VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, now())
                            """,
                            metadata["name"],
                            metadata["description"],
                            metadata["tools"],
                            metadata["model"],
                            metadata["body_markdown"],
                            metadata["body_version"],
                            metadata["reports_to"],
                            metadata["hierarchy_path"],
                            metadata["filesystem_path"],
                            metadata["filesystem_hash"],
                        )
                        result.created += 1

                except Exception as e:
                    result.errors.append(f"{filepath.name}: {e}")

        return result


class SkillDefinitionSyncer:
    """Sync skill definitions from filesystem to database."""

    def __init__(self, pool: asyncpg.Pool, skills_dir: Path):
        self.pool = pool
        self.skills_dir = skills_dir

    async def sync(self, dry_run: bool = False) -> SyncResult:
        """Sync all skills from filesystem to database."""
        result = SyncResult(entity_type="skills")

        if not self.skills_dir.exists():
            result.errors.append(f"Skills directory not found: {self.skills_dir}")
            return result

        # Find all skill directories (contain SKILL.md)
        skill_dirs = [d for d in self.skills_dir.iterdir() if d.is_dir() and not d.name.startswith("_")]

        async with self.pool.acquire() as conn:
            for skill_dir in skill_dirs:
                try:
                    metadata = extract_skill_metadata(skill_dir)
                    if not metadata:
                        continue

                    if dry_run:
                        exists = await conn.fetchval(
                            "SELECT EXISTS(SELECT 1 FROM agents.skills WHERE slug = $1)",
                            metadata["slug"],
                        )
                        if exists:
                            result.unchanged += 1
                        else:
                            result.created += 1
                        continue

                    # Check existing hash
                    existing = await conn.fetchrow(
                        "SELECT folder_hash FROM agents.skills WHERE slug = $1",
                        metadata["slug"],
                    )

                    if existing:
                        if existing["folder_hash"] == metadata["folder_hash"]:
                            result.unchanged += 1
                            continue

                        # Update existing
                        await conn.execute(
                            """
                            UPDATE agents.skills SET
                                name = $2,
                                description = $3,
                                trigger_phrases = $4,
                                templates = $5,
                                is_user_invocable = $6,
                                specialties = $7,
                                shared_refs = $8,
                                skill_type = $9,
                                parent_skill = $10,
                                filesystem_path = $11,
                                folder_hash = $12,
                                last_synced_at = now(),
                                updated_at = now()
                            WHERE slug = $1
                            """,
                            metadata["slug"],
                            metadata["name"],
                            metadata["description"],
                            metadata["trigger_phrases"],
                            metadata["templates"],
                            metadata["is_user_invocable"],
                            json.dumps(metadata["specialties"]) if metadata["specialties"] else None,
                            metadata["shared_refs"],
                            metadata["skill_type"],
                            metadata["parent_skill"],
                            metadata["filesystem_path"],
                            metadata["folder_hash"],
                        )
                        result.updated += 1
                    else:
                        # Insert new
                        await conn.execute(
                            """
                            INSERT INTO agents.skills
                            (slug, name, description, trigger_phrases,
                             templates, is_user_invocable, specialties, shared_refs,
                             skill_type, parent_skill, filesystem_path, folder_hash, last_synced_at)
                            VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, now())
                            """,
                            metadata["slug"],
                            metadata["name"],
                            metadata["description"],
                            metadata["trigger_phrases"],
                            metadata["templates"],
                            metadata["is_user_invocable"],
                            json.dumps(metadata["specialties"]) if metadata["specialties"] else None,
                            metadata["shared_refs"],
                            metadata["skill_type"],
                            metadata["parent_skill"],
                            metadata["filesystem_path"],
                            metadata["folder_hash"],
                        )
                        result.created += 1

                except Exception as e:
                    result.errors.append(f"{skill_dir.name}: {e}")

        return result


async def sync_all_definitions(
    pool: asyncpg.Pool,
    agents_dir: Path | None = None,
    skills_dir: Path | None = None,
    dry_run: bool = False,
) -> dict[str, SyncResult]:
    """Sync all definitions from filesystem to database.

    Args:
        pool: Database connection pool
        agents_dir: Path to .claude/agents/ directory
        skills_dir: Path to .claude/skills/ directory
        dry_run: If True, report what would be synced without making changes

    Returns:
        Dict mapping entity type to SyncResult
    """
    results: dict[str, SyncResult] = {}

    if agents_dir:
        agent_syncer = AgentDefinitionSyncer(pool, agents_dir)
        results["agents"] = await agent_syncer.sync(dry_run=dry_run)

    if skills_dir:
        skill_syncer = SkillDefinitionSyncer(pool, skills_dir)
        results["skills"] = await skill_syncer.sync(dry_run=dry_run)

    return results
