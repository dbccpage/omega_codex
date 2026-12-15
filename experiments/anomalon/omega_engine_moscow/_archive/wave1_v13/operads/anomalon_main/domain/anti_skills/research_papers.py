"""Active Research Paper Anti-Skills Register.

Re-exports definition and catalog entries for backward compatibility.
AuthorityEffect: None.
"""

from __future__ import annotations

from .research_anti_skill import AntiSkillDefinition
from .research_anti_skill_catalog import (
    ACTIVE_ANTI_SKILLS,
    get_anti_skill_by_id,
    get_anti_skill_by_number,
    total_anti_skills_count,
)

__all__ = [
    "AntiSkillDefinition",
    "ACTIVE_ANTI_SKILLS",
    "get_anti_skill_by_id",
    "get_anti_skill_by_number",
    "total_anti_skills_count",
]
