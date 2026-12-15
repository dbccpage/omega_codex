"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Skills SQLAlchemy Models (DEPRECATED)

WARNING: These models reference tables that have been dropped as of Sprint 032.
The agents.skill_definitions and agents.skills tables no longer exist.
This module is kept for backward compatibility but should not be used.

Use backend.agents.models.SkillDefinition for new skill definitions.
Use backend.agents.models.AgentSkill for agent-skill mappings.
"""

import warnings

warnings.warn(
    "backend.skills.models is deprecated. Tables skill_definitions and skills have been dropped.",
    DeprecationWarning,
    stacklevel=2,
)

from datetime import datetime  # noqa: E402

from sqlalchemy import (  # noqa: E402
    Column,
    DateTime,
    ForeignKey,
    Integer,
    Numeric,
    String,
    Text,
)
from sqlalchemy.dialects.postgresql import BIGINT, JSONB, UUID  # noqa: E402

from backend.skills.db import SCHEMA, Base  # noqa: E402


class SkillDefinition(Base):
    """DEPRECATED: Skill definitions - table has been dropped."""

    __tablename__ = "skill_definitions"
    __table_args__ = {"schema": SCHEMA, "extend_existing": True}

    skill_id = Column(String(100), primary_key=True)
    skill_name = Column(String(200), nullable=False)
    category = Column(String(50), nullable=False)
    subcategory = Column(String(50))
    version = Column(String(20), nullable=False)
    description = Column(Text, nullable=False)
    complexity = Column(Integer, nullable=False)

    requires_capabilities_primary = Column(BIGINT, nullable=False, default=0)
    requires_capabilities_extended = Column(BIGINT, nullable=False, default=0)
    requires_tools = Column(BIGINT, nullable=False, default=0)

    steps = Column(JSONB, nullable=False)
    quality_gates = Column(JSONB, nullable=False)
    examples = Column(JSONB)
    related_skills = Column(JSONB)

    file_path = Column(Text)

    created_at = Column(DateTime, default=datetime.utcnow)
    updated_at = Column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    def __repr__(self):
        return f"<SkillDefinition {self.skill_id}: {self.skill_name}>"


class AgentSkill(Base):
    """DEPRECATED: Agent-skill assignments - table has been dropped."""

    __tablename__ = "skills"
    __table_args__ = {"schema": SCHEMA, "extend_existing": True}

    agent_id = Column(UUID(as_uuid=True), primary_key=True)
    skill_id = Column(
        String(100),
        ForeignKey(f"{SCHEMA}.skill_definitions.skill_id", ondelete="RESTRICT"),
        primary_key=True,
    )

    assigned_at = Column(DateTime, default=datetime.utcnow)
    proficiency = Column(String(20), default="basic")
    last_used_at = Column(DateTime)
    times_invoked = Column(Integer, default=0)
    success_rate = Column(Numeric(5, 2))

    def __repr__(self):
        return f"<AgentSkill agent:{self.agent_id} skill:{self.skill_id} proficiency:{self.proficiency}>"
