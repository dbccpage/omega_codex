"""
--- yaml
title: cli
file_name: cli.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/cli.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Skills CLI Utilities

Command-line tools for skill discovery, inspection, and testing.

Usage:
    # File-based commands
    python -m backend.skills.cli discover [--path PATH]
    python -m backend.skills.cli show SKILL_ID
    python -m backend.skills.cli list
    python -m backend.skills.cli validate PATH

    # Database commands (S2C-004)
    python -m backend.skills.cli agent-skills --agent AGENT_NAME
    python -m backend.skills.cli db-show --skill SKILL_ID
    python -m backend.skills.cli invoke --skill SKILL_ID --agent AGENT_NAME
"""

import argparse
import re
import sys
from datetime import datetime
from pathlib import Path
from typing import List, Optional

from backend.skills.parser import SkillParseError, parse_skill_file

# Default skills directory
DEFAULT_SKILLS_DIR = Path("prompts/agents/skills")


def discover_skills(skills_dir: Optional[Path] = None) -> List[Path]:
    """
    Discover all skill markdown files in directory.

    Args:
        skills_dir: Directory to scan (defaults to DEFAULT_SKILLS_DIR)

    Returns:
        List of skill file paths
    """
    if skills_dir is None:
        skills_dir = DEFAULT_SKILLS_DIR

    if not skills_dir.exists():
        print(f"[ERROR] Skills directory not found: {skills_dir}")
        return []

    # Find all .md files (excluding _TEMPLATE.md and _REGISTRY.md)
    skill_files = []
    for md_file in skills_dir.rglob("*.md"):
        filename = md_file.name
        if filename not in ("_TEMPLATE.md", "_REGISTRY.md", "README.md"):
            skill_files.append(md_file)

    return sorted(skill_files)


def list_skills(skills_dir: Optional[Path] = None) -> None:
    """
    List all discovered skills.

    Args:
        skills_dir: Directory to scan
    """
    skill_files = discover_skills(skills_dir)

    if not skill_files:
        print("[INFO] No skills found")
        return

    print(f"\nDiscovered {len(skill_files)} skills:")
    print(f"{'File':<50} {'Skill ID':<30} {'Category':<15} {'Complexity':<10}")
    print("-" * 110)

    for skill_file in skill_files:
        try:
            skill = parse_skill_file(skill_file)
            rel_path = skill_file.relative_to(DEFAULT_SKILLS_DIR)

            print(f"{str(rel_path):<50} {skill.skill_id:<30} {skill.category.value:<15} {skill.complexity:<10}")
        except SkillParseError as e:
            rel_path = skill_file.relative_to(DEFAULT_SKILLS_DIR)
            print(f"{str(rel_path):<50} [PARSE ERROR: {str(e)}]")
        except Exception as e:
            rel_path = skill_file.relative_to(DEFAULT_SKILLS_DIR)
            print(f"{str(rel_path):<50} [ERROR: {str(e)}]")

    print()


def show_skill(skill_id: str, skills_dir: Optional[Path] = None) -> None:
    """
    Display detailed information about a skill.

    Args:
        skill_id: Skill identifier
        skills_dir: Directory to scan
    """
    skill_files = discover_skills(skills_dir)

    # Find matching skill
    matching_skill = None
    matching_file = None

    for skill_file in skill_files:
        try:
            skill = parse_skill_file(skill_file)
            if skill.skill_id == skill_id:
                matching_skill = skill
                matching_file = skill_file
                break
        except (SkillParseError, Exception):
            continue

    if not matching_skill:
        print(f"[ERROR] Skill not found: {skill_id}")
        print("\nTip: Use 'python -m backend.skills.cli list' to see available skills")
        return

    # Display skill details
    print(f"\n{'=' * 80}")
    print(f"Skill: {matching_skill.skill_name}")
    print(f"{'=' * 80}")
    print(f"Skill ID:     {matching_skill.skill_id}")
    print(f"Category:     {matching_skill.category.value}")
    if matching_skill.subcategory:
        print(f"Subcategory:  {matching_skill.subcategory}")
    print(f"Version:      {matching_skill.version}")
    print(f"Complexity:   {matching_skill.complexity}/5")
    # matching_file is guaranteed set when matching_skill is set (lines 104-111)
    assert matching_file is not None
    print(f"File:         {matching_file.relative_to(DEFAULT_SKILLS_DIR)}")

    print(f"\nDescription:\n{matching_skill.description}")

    # Requirements
    print("\nRequirements:")
    print(f"  Capabilities (Primary):  {hex(matching_skill.requires_capabilities_primary)}")
    print(f"  Capabilities (Extended): {hex(matching_skill.requires_capabilities_extended)}")
    print(f"  Tools:                   {hex(matching_skill.requires_tools)}")

    # Steps
    print(f"\nSteps ({len(matching_skill.steps)}):")
    for step in matching_skill.steps:
        print(f"  {step.step}. {step.name}")
        for action in step.actions:
            print(f"     - {action}")

    # Quality Gates
    print(f"\nQuality Gates ({len(matching_skill.quality_gates.gates)}):")
    for gate in matching_skill.quality_gates.gates:
        print(f"  [ ] {gate.description}")

    # Examples (if any)
    if matching_skill.examples:
        print(f"\nExamples ({len(matching_skill.examples)}):")
        for example in matching_skill.examples:
            print(f"  - {example.example_id}: {example.scenario}")

    # Related Skills (if any)
    if matching_skill.related_skills:
        print("\nRelated Skills:")
        for related in matching_skill.related_skills:
            print(f"  - {related}")

    print(f"{'=' * 80}\n")


def validate_skill(file_path: Path) -> None:
    """
    Validate a skill markdown file.

    Args:
        file_path: Path to skill file
    """
    if not file_path.exists():
        print(f"[ERROR] File not found: {file_path}")
        sys.exit(1)

    print(f"Validating: {file_path}")

    try:
        # Read file and parse content (bypasses path validation for testing)
        from backend.skills.parser import parse_skill_markdown

        content = file_path.read_text(encoding="utf-8")
        skill = parse_skill_markdown(content, str(file_path))

        print("[OK] Skill is valid!")
        print(f"  Skill ID: {skill.skill_id}")
        print(f"  Name: {skill.skill_name}")
        print(f"  Category: {skill.category.value}")
        print(f"  Version: {skill.version}")
        print(f"  Complexity: {skill.complexity}/5")
        print(f"  Steps: {len(skill.steps)}")
        print(f"  Quality Gates: {len(skill.quality_gates.gates)}")
    except SkillParseError as e:
        print(f"[ERROR] Parsing failed: {e}")
        sys.exit(1)
    except Exception as e:
        print(f"[ERROR] Validation failed: {e}")
        import traceback

        traceback.print_exc()
        sys.exit(1)


def export_skill_json(skill_id: str, skills_dir: Optional[Path] = None, output_file: Optional[Path] = None) -> None:
    """
    Export skill definition to JSON.

    Args:
        skill_id: Skill identifier
        skills_dir: Directory to scan
        output_file: Output file path (stdout if None)
    """
    skill_files = discover_skills(skills_dir)

    # Find matching skill
    matching_skill = None

    for skill_file in skill_files:
        try:
            skill = parse_skill_file(skill_file)
            if skill.skill_id == skill_id:
                matching_skill = skill
                break
        except (SkillParseError, Exception):
            continue

    if not matching_skill:
        print(f"[ERROR] Skill not found: {skill_id}", file=sys.stderr)
        sys.exit(1)

    # Export to JSON
    skill_json = matching_skill.model_dump_json(indent=2)

    if output_file:
        output_file.write_text(skill_json, encoding="utf-8")
        print(f"[OK] Exported to: {output_file}")
    else:
        print(skill_json)


# =============================================================================
# INPUT VALIDATION (S2C-004)
# =============================================================================

# Regex patterns for input validation
SKILL_ID_PATTERN = re.compile(r"^[a-z][a-z0-9_-]{0,99}$")
AGENT_NAME_PATTERN = re.compile(r"^[a-zA-Z][a-zA-Z0-9_ -]{0,199}$")


def validate_skill_id(skill_id: str) -> str:
    """Validate skill_id format."""
    if not skill_id or len(skill_id) > 100:
        raise ValueError(f"Invalid skill_id length: {len(skill_id) if skill_id else 0}")
    if not SKILL_ID_PATTERN.match(skill_id):
        raise ValueError(f"Invalid skill_id format: {skill_id}")
    return skill_id


def validate_agent_name(agent_name: str) -> str:
    """Validate agent_name format."""
    if not agent_name or len(agent_name) > 200:
        raise ValueError(f"Invalid agent_name length: {len(agent_name) if agent_name else 0}")
    if not AGENT_NAME_PATTERN.match(agent_name):
        raise ValueError(f"Invalid agent_name format: {agent_name}")
    return agent_name


# =============================================================================
# DATABASE COMMANDS (S2C-004)
# =============================================================================


def get_db_session():
    """Get database session for skills queries."""
    from backend.skills.db import get_skills_session

    return get_skills_session()


def agent_skills_cmd(agent_name: str) -> None:
    """
    List skills assigned to an agent from database.

    Args:
        agent_name: Agent name to query
    """
    from sqlalchemy import text

    agent_name = validate_agent_name(agent_name)
    db = get_db_session()

    try:
        # Find agent by name
        result = db.execute(
            text("""
                SELECT agent_id, agent_name, level_code
                FROM agents.agents
                WHERE agent_name ILIKE :name
                LIMIT 1
            """),
            {"name": f"%{agent_name}%"},
        )
        agent = result.fetchone()

        if not agent:
            print(f"[ERROR] Agent not found: {agent_name}")
            return

        agent_id, full_name, level_code = agent
        print(f"\nAgent: {full_name}")
        print(f"ID: {agent_id}")
        print(f"Level: {level_code or 'N/A'}")

        # Get assigned skills
        result = db.execute(
            text("""
                SELECT
                    sd.skill_id,
                    sd.skill_name,
                    sd.category,
                    sd.complexity,
                    s.proficiency,
                    s.times_invoked,
                    s.last_used_at
                FROM agents.skills s
                JOIN agents.skill_definitions sd ON s.skill_id = sd.skill_id
                WHERE s.agent_id = :agent_id
                ORDER BY sd.category, sd.skill_name
            """),
            {"agent_id": str(agent_id)},
        )
        skills = result.fetchall()

        if not skills:
            print("\n[INFO] No skills assigned to this agent")
            return

        print(f"\nAssigned Skills ({len(skills)}):")
        print(f"{'Skill ID':<30} {'Name':<25} {'Category':<12} {'Prof.':<12} {'Used':<6}")
        print("-" * 90)

        for skill in skills:
            skill_id, name, category, complexity, proficiency, times_invoked, last_used = skill
            print(f"{skill_id:<30} {name[:24]:<25} {category:<12} {proficiency:<12} {times_invoked or 0:<6}")

        print()

    finally:
        db.close()


def db_show_skill_cmd(skill_id: str) -> None:
    """
    Show skill details from database.

    Args:
        skill_id: Skill ID to display
    """
    from sqlalchemy import text

    skill_id = validate_skill_id(skill_id)
    db = get_db_session()

    try:
        result = db.execute(
            text("""
                SELECT
                    skill_id, skill_name, category, subcategory,
                    version, description, complexity,
                    requires_capabilities_primary, requires_capabilities_extended,
                    requires_tools, steps, quality_gates,
                    examples, related_skills, file_path,
                    created_at, updated_at
                FROM agents.skill_definitions
                WHERE skill_id = :skill_id
            """),
            {"skill_id": skill_id},
        )
        skill = result.fetchone()

        if not skill:
            print(f"[ERROR] Skill not found: {skill_id}")
            return

        (
            sid,
            name,
            category,
            subcategory,
            version,
            description,
            complexity,
            cap_primary,
            cap_extended,
            tools,
            steps,
            quality_gates,
            examples,
            related,
            file_path,
            created_at,
            updated_at,
        ) = skill

        print(f"\n{'=' * 80}")
        print(f"Skill: {name}")
        print(f"{'=' * 80}")
        print(f"ID:           {sid}")
        print(f"Category:     {category}")
        if subcategory:
            print(f"Subcategory:  {subcategory}")
        print(f"Version:      {version}")
        print(f"Complexity:   {complexity}/5")
        if file_path:
            print(f"File:         {file_path}")

        print(f"\nDescription:\n{description[:500] if description else 'N/A'}")

        print("\nRequirements:")
        print(f"  Capabilities (Primary):  {hex(cap_primary or 0)}")
        print(f"  Capabilities (Extended): {hex(cap_extended or 0)}")
        print(f"  Tools:                   {hex(tools or 0)}")

        if steps and isinstance(steps, list):
            print(f"\nSteps ({len(steps)}):")
            for step in steps[:5]:
                if isinstance(step, dict):
                    print(f"  - {step.get('name', 'Step')}")
            if len(steps) > 5:
                print(f"  ... and {len(steps) - 5} more")

        # Count assigned agents
        result = db.execute(
            text("""
                SELECT COUNT(*) FROM agents.skills WHERE skill_id = :skill_id
            """),
            {"skill_id": skill_id},
        )
        agent_count = result.scalar()
        print(f"\nAssigned to: {agent_count} agents")

        print(f"{'=' * 80}\n")

    finally:
        db.close()


def invoke_skill_cmd(skill_id: str, agent_name: str, activity_id: Optional[int] = None) -> None:
    """
    Record a skill invocation for an agent.

    Args:
        skill_id: Skill ID
        agent_name: Agent name
        activity_id: Optional activity ID
    """
    from sqlalchemy import text

    skill_id = validate_skill_id(skill_id)
    agent_name = validate_agent_name(agent_name)
    db = get_db_session()

    try:
        # Find agent
        result = db.execute(
            text("""
                SELECT agent_id, agent_name
                FROM agents.agents
                WHERE agent_name ILIKE :name
                LIMIT 1
            """),
            {"name": f"%{agent_name}%"},
        )
        agent = result.fetchone()

        if not agent:
            print(f"[ERROR] Agent not found: {agent_name}")
            return

        agent_id, full_name = agent

        # Verify skill exists and is assigned
        result = db.execute(
            text("""
                SELECT s.proficiency, s.times_invoked
                FROM agents.skills s
                WHERE s.agent_id = :agent_id AND s.skill_id = :skill_id
            """),
            {"agent_id": str(agent_id), "skill_id": skill_id},
        )
        assignment = result.fetchone()

        if not assignment:
            print(f"[ERROR] Skill '{skill_id}' not assigned to agent '{full_name}'")
            return

        proficiency, times_invoked = assignment

        # Update invocation count
        db.execute(
            text("""
                UPDATE agents.skills
                SET times_invoked = times_invoked + 1,
                    last_used_at = :now
                WHERE agent_id = :agent_id AND skill_id = :skill_id
            """),
            {
                "agent_id": str(agent_id),
                "skill_id": skill_id,
                "now": datetime.utcnow(),
            },
        )
        db.commit()

        print("\n[OK] Skill invocation recorded")
        print(f"  Agent:       {full_name}")
        print(f"  Skill:       {skill_id}")
        print(f"  Proficiency: {proficiency}")
        print(f"  Total uses:  {(times_invoked or 0) + 1}")
        if activity_id:
            print(f"  Activity ID: {activity_id}")
        print()

    finally:
        db.close()


def main():
    """CLI entry point."""
    parser = argparse.ArgumentParser(description="Skills management CLI")
    subparsers = parser.add_subparsers(dest="command", help="Command to execute")

    # discover command
    discover_parser = subparsers.add_parser("discover", help="Discover all skill files")
    discover_parser.add_argument("--path", type=Path, help="Skills directory path")

    # list command
    list_parser = subparsers.add_parser("list", help="List all discovered skills")
    list_parser.add_argument("--path", type=Path, help="Skills directory path")

    # show command
    show_parser = subparsers.add_parser("show", help="Show skill details")
    show_parser.add_argument("skill_id", help="Skill ID to display")
    show_parser.add_argument("--path", type=Path, help="Skills directory path")

    # validate command
    validate_parser = subparsers.add_parser("validate", help="Validate skill markdown file")
    validate_parser.add_argument("file_path", type=Path, help="Path to skill markdown file")

    # export command
    export_parser = subparsers.add_parser("export", help="Export skill to JSON")
    export_parser.add_argument("skill_id", help="Skill ID to export")
    export_parser.add_argument("--path", type=Path, help="Skills directory path")
    export_parser.add_argument("--output", type=Path, help="Output file path (defaults to stdout)")

    # ==========================================================================
    # DATABASE COMMANDS (S2C-004)
    # ==========================================================================

    # agent-skills command - list skills for an agent from DB
    agent_skills_parser = subparsers.add_parser("agent-skills", help="List skills assigned to an agent (from database)")
    agent_skills_parser.add_argument("--agent", "-a", required=True, help="Agent name to query")

    # db-show command - show skill from database
    db_show_parser = subparsers.add_parser("db-show", help="Show skill details from database")
    db_show_parser.add_argument("--skill", "-s", required=True, help="Skill ID to display")

    # invoke command - record skill invocation
    invoke_parser = subparsers.add_parser("invoke", help="Record a skill invocation for an agent")
    invoke_parser.add_argument("--skill", "-s", required=True, help="Skill ID to invoke")
    invoke_parser.add_argument("--agent", "-a", required=True, help="Agent name")
    invoke_parser.add_argument("--activity", "-t", type=int, help="Activity ID (optional)")

    args = parser.parse_args()

    if not args.command:
        parser.print_help()
        return

    try:
        if args.command == "discover":
            skill_files = discover_skills(args.path if hasattr(args, "path") else None)
            print(f"\nDiscovered {len(skill_files)} skill files:")
            for skill_file in skill_files:
                print(f"  {skill_file.relative_to(DEFAULT_SKILLS_DIR)}")
            print()

        elif args.command == "list":
            list_skills(args.path if hasattr(args, "path") else None)

        elif args.command == "show":
            show_skill(args.skill_id, args.path if hasattr(args, "path") else None)

        elif args.command == "validate":
            validate_skill(args.file_path)

        elif args.command == "export":
            export_skill_json(
                args.skill_id,
                args.path if hasattr(args, "path") else None,
                args.output if hasattr(args, "output") else None,
            )

        # Database commands (S2C-004)
        elif args.command == "agent-skills":
            agent_skills_cmd(args.agent)

        elif args.command == "db-show":
            db_show_skill_cmd(args.skill)

        elif args.command == "invoke":
            invoke_skill_cmd(
                args.skill,
                args.agent,
                args.activity if hasattr(args, "activity") else None,
            )

    except KeyboardInterrupt:
        print("\n[INFO] Interrupted by user")
        sys.exit(130)
    except Exception as e:
        print(f"[ERROR] {e}")
        import traceback

        traceback.print_exc()
        sys.exit(1)


if __name__ == "__main__":
    main()
