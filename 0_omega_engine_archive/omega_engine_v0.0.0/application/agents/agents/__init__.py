"""
Agents module - Core agent definitions and hierarchy.

Schema: agents
Tables: agents, hierarchy_levels, councils, agent_councils, skills
"""

from .db import SCHEMA, get_agents_session, get_db
from .models import (
    Agent,
    Council,
    HierarchyLevel,
    Skill,
    SkillDefinition,  # Backward compatibility alias for Skill
)

__all__ = [
    # DB
    "SCHEMA",
    "get_agents_session",
    "get_db",
    # Models
    "Agent",
    "Council",
    "HierarchyLevel",
    "Skill",
    "SkillDefinition",  # Deprecated alias for Skill
]
