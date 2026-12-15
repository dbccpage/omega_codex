"""
--- yaml
title: service
file_name: service.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/service.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Skills Service

Provides skills lookup and integration for agent invocation.
Sprint 002c1 - S2C-006: Integrate Skills with Agent Invoker

Enhanced S2C-006:
- Added get_skills_by_agent_code() for agent_code string lookup
- Added get_all_agent_skills() for prompt context
- Added skill invocation tracking improvements
"""

from datetime import datetime
from typing import List, Optional
from uuid import UUID

from sqlalchemy import text
from sqlalchemy.orm import Session

from backend.logging_config import get_logger

log = get_logger(__name__)


def get_skills_by_agent_code(db: Session, agent_code: str) -> List[dict]:
    """
    Get all skills assigned to an agent by agent_code/slug/name.

    Searches by agent_slug first (exact match), then by agent_name (ILIKE).

    Args:
        db: Database session
        agent_code: Agent identifier - can be slug (e.g., "logos_backend_dev")
                   or partial name (e.g., "backend developer")

    Returns:
        List of skill definitions with proficiency
    """
    # Try exact slug match first
    result = db.execute(
        text("""
        SELECT
            sd.skill_id,
            sd.skill_name,
            sd.category,
            sd.description,
            sd.complexity,
            sd.steps,
            sd.quality_gates,
            ags.proficiency
        FROM agents.skill_definitions sd
        JOIN agents.skills ags ON sd.skill_id = ags.skill_id
        JOIN agents.agents a ON ags.agent_id = a.agent_id
        WHERE a.agent_slug = :agent_code
        ORDER BY sd.category, sd.skill_name
    """),
        {"agent_code": agent_code},
    )

    skills = []
    for row in result:
        skills.append(
            {
                "skill_id": row[0],
                "skill_name": row[1],
                "category": row[2],
                "description": row[3],
                "complexity": row[4],
                "steps": row[5],
                "quality_gates": row[6],
                "proficiency": row[7],
            }
        )

    # If no slug match, try agent_name ILIKE
    if not skills:
        result = db.execute(
            text("""
            SELECT
                sd.skill_id,
                sd.skill_name,
                sd.category,
                sd.description,
                sd.complexity,
                sd.steps,
                sd.quality_gates,
                ags.proficiency
            FROM agents.skill_definitions sd
            JOIN agents.skills ags ON sd.skill_id = ags.skill_id
            JOIN agents.agents a ON ags.agent_id = a.agent_id
            WHERE a.agent_name ILIKE :pattern
            ORDER BY sd.category, sd.skill_name
            LIMIT 50
        """),
            {"pattern": f"%{agent_code}%"},
        )

        for row in result:
            skills.append(
                {
                    "skill_id": row[0],
                    "skill_name": row[1],
                    "category": row[2],
                    "description": row[3],
                    "complexity": row[4],
                    "steps": row[5],
                    "quality_gates": row[6],
                    "proficiency": row[7],
                }
            )

    log.debug(f"Found {len(skills)} skills for agent_code={agent_code}")
    return skills


def get_default_phase_skills(phase: str) -> List[dict]:
    """
    Get default skills for a construction phase.

    Returns hardcoded skills for phases when no database available.

    Args:
        phase: Construction phase name (e.g., "test_strategy", "review")

    Returns:
        List of skill definitions appropriate for the phase
    """
    # Map phases to recommended skills
    PHASE_SKILLS = {
        "triage": ["sprint-planning", "code-review"],
        "architecture": ["architecture-decision-records", "api-design-principles"],
        "task_breakdown": ["sprint-planning"],
        "estimation": ["sprint-planning"],
        "test_strategy": ["run-tests", "debug", "security-scan"],
        "review": ["code-review", "security-scan", "lint"],
        "approval": ["code-review"],
    }

    skill_names = PHASE_SKILLS.get(phase, [])
    return [{"skill_name": name, "category": "core"} for name in skill_names]


def get_agent_skills(db: Session, agent_id: UUID) -> List[dict]:
    """
    Get all skills assigned to an agent.

    Args:
        db: Database session
        agent_id: Agent UUID

    Returns:
        List of skill definitions with proficiency
    """
    result = db.execute(
        text("""
        SELECT
            sd.skill_id,
            sd.skill_name,
            sd.category,
            sd.description,
            sd.complexity,
            sd.steps,
            sd.quality_gates,
            ags.proficiency
        FROM agents.skill_definitions sd
        JOIN agents.skills ags ON sd.skill_id = ags.skill_id
        WHERE ags.agent_id = :agent_id
        ORDER BY sd.category, sd.skill_name
    """),
        {"agent_id": str(agent_id)},
    )

    skills = []
    for row in result:
        skills.append(
            {
                "skill_id": row[0],
                "skill_name": row[1],
                "category": row[2],
                "description": row[3],
                "complexity": row[4],
                "steps": row[5],
                "quality_gates": row[6],
                "proficiency": row[7],
            }
        )

    return skills


def format_skills_for_prompt(skills: List[dict]) -> str:
    """
    Format skills list for inclusion in agent prompt.

    Args:
        skills: List of skill definitions

    Returns:
        Markdown-formatted skills context
    """
    if not skills:
        return "No specific skills assigned."

    lines = []
    for skill in skills:
        lines.append(f"### {skill['skill_name']} (`{skill['skill_id']}`)")
        lines.append(f"**Proficiency**: {skill['proficiency']} | **Complexity**: {skill['complexity']}/5")

        if skill.get("description"):
            desc = (
                skill["description"][:200] + "..."
                if len(skill.get("description", "")) > 200
                else skill.get("description", "")
            )
            lines.append(f"\n{desc}")

        # Add step summary
        steps = skill.get("steps", [])
        if steps and isinstance(steps, list):
            lines.append(f"\n**Steps** ({len(steps)} total):")
            for step in steps[:3]:  # Show first 3 steps
                if isinstance(step, dict):
                    lines.append(f"  {step.get('step', '?')}. {step.get('name', 'Step')}")
            if len(steps) > 3:
                lines.append(f"  ... and {len(steps) - 3} more steps")

        lines.append("")  # Blank line between skills

    return "\n".join(lines)


def record_skill_invocation(
    db: Session,
    skill_id: str,
    agent_id: UUID,
    activity_id: int,
    context: dict,
) -> Optional[int]:
    """
    Record that an agent used a skill during an activity.

    Note: Skill invocation tracking table has been deferred. This function
    updates the agent's skill usage stats in agents.skills table.

    Args:
        db: Database session
        skill_id: Skill identifier
        agent_id: Agent UUID
        activity_id: Activity ID
        context: Invocation context (stored in agent_activity, not here)

    Returns:
        None (detailed invocation tracking deferred)
    """

    # Update times_invoked and last_used_at in agents.skills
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

    log.info(
        "Skill usage recorded",
        skill_id=skill_id,
        agent_id=str(agent_id),
        activity_id=activity_id,
    )

    return None  # Invocation ID tracking deferred


def calculate_success_rate(
    current_rate: Optional[float],
    current_count: int,
    new_success: bool,
) -> float:
    """
    Calculate updated success rate using running average.

    This is the canonical formula used by both the MCP server and test scripts
    to maintain consistent skill success rate tracking.

    Formula: new_rate = (old_rate * old_count + new_success) / (old_count + 1)
    Where new_success is 100.0 if successful, 0.0 if failed.

    Args:
        current_rate: Current success rate (0.0-100.0), or None if no history
        current_count: Number of previous invocations
        new_success: Whether the current invocation succeeded

    Returns:
        Updated success rate (0.0-100.0)

    Examples:
        >>> calculate_success_rate(None, 0, True)
        100.0
        >>> calculate_success_rate(None, 0, False)
        0.0
        >>> calculate_success_rate(100.0, 2, False)
        66.66666666666667
        >>> calculate_success_rate(75.0, 3, True)
        81.25
    """
    if current_count == 0 or current_rate is None:
        # First invocation
        return 100.0 if new_success else 0.0

    # Running average calculation
    old_total = current_rate * current_count
    new_value = 100.0 if new_success else 0.0
    new_count = current_count + 1

    return (old_total + new_value) / new_count
