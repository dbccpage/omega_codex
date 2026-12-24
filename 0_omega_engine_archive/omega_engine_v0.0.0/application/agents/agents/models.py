"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/application/agents/agents/models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Agents Schema SQLAlchemy Models (SQLAlchemy 2.0 style)

Core agent definitions and hierarchy management.

Tables:
- agents.agents - Agent definitions with tools array and skill_id FK
- agents.hierarchy_levels - Anomalon hierarchy level definitions
- agents.councils - Council definitions at L1, L2, L3 levels
- agents.agent_councils - Agent-council junction table
- agents.skills - Skill definitions synced from .claude/skills/ (one-to-one with agents)
  - Now includes specialties (JSONB) and shared_refs (TEXT[]) for faculty agents
  - body_markdown column DROPPED in Sprint 033 - filesystem is source of truth

Dropped tables (Sprint 032):
- agents.capabilities, agents.agent_capabilities
- agents.roles, agents.agent_roles
- agents.teams, agents.agent_managers, agents.agent_manager_types
- agents.tools, agents.agent_tools
- agents.skills_definitions_legacy, agents.skill_definitions_legacy
- agents.agent_anomalon_position (replaced by agent_councils)
- agents.departments, agents.agent_departments
- agents.agent_definitions, agents.levels
- agents.skill_definitions_v2 (renamed to agents.skill_definitions, then to agents.skills)
- agents.agent_skills (replaced by agents.skill_id FK on agents)
"""

from datetime import datetime
from typing import Optional
from uuid import UUID as PyUUID

from sqlalchemy import Boolean, ForeignKey, Integer, String, Text
from sqlalchemy.dialects.postgresql import ARRAY, BIGINT, UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from .db import SCHEMA, Base


class Agent(Base):
    """Agent definitions - matches actual agents.agents table structure."""

    __tablename__ = "agents"
    __table_args__ = {"schema": SCHEMA}

    # Identity
    agent_id: Mapped[PyUUID] = mapped_column(UUID(as_uuid=True), primary_key=True)
    agent_name: Mapped[str] = mapped_column(String(200))

    # File path to agent prompt
    path: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Description
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Tools array - from agent front matter
    tools: Mapped[list[str]] = mapped_column(ARRAY(Text), default=list)

    # One-to-one skill assignment
    skill_id: Mapped[Optional[PyUUID]] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{SCHEMA}.skills.skill_id", ondelete="SET NULL"),
        nullable=True,
    )

    # Timestamps
    created_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    updated_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    # Relationships
    skill: Mapped[Optional["Skill"]] = relationship(back_populates="agent")

    def __repr__(self) -> str:
        return f"<Agent {self.agent_id}: {self.agent_name}>"


class HierarchyLevel(Base):
    """Anomalon hierarchy level definitions."""

    __tablename__ = "hierarchy_levels"
    __table_args__ = {"schema": SCHEMA}

    level_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    level_code: Mapped[str] = mapped_column(String(20), unique=True)
    level_name: Mapped[str] = mapped_column(String(100))
    max_children: Mapped[int] = mapped_column(Integer)
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    def __repr__(self) -> str:
        return f"<HierarchyLevel {self.level_code}: {self.level_name}>"


class Council(Base):
    """Council definitions at L1, L2, L3 levels."""

    __tablename__ = "councils"
    __table_args__ = {"schema": SCHEMA}

    council_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    council_code: Mapped[str] = mapped_column(String(100), unique=True)
    council_name: Mapped[str] = mapped_column(String(200))
    level_id: Mapped[int] = mapped_column(ForeignKey(f"{SCHEMA}.hierarchy_levels.level_id"))
    parent_council_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.councils.council_id"), nullable=True)
    bitmap_value: Mapped[int] = mapped_column(BIGINT)
    bitmap_mask: Mapped[int] = mapped_column(BIGINT)
    leader_agent_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.agents.agent_id"), nullable=True)
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    engines: Mapped[list[str]] = mapped_column(ARRAY(Text), default=list)
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    level: Mapped["HierarchyLevel"] = relationship()
    parent_council: Mapped[Optional["Council"]] = relationship(remote_side=[council_id])
    leader_agent: Mapped[Optional["Agent"]] = relationship()

    def __repr__(self) -> str:
        return f"<Council {self.council_code}: {self.council_name}>"


class Skill(Base):
    """Skill definitions synced from .claude/skills/*/SKILL.md. One-to-one with agents."""

    __tablename__ = "skills"
    __table_args__ = {"schema": SCHEMA}

    skill_id: Mapped[PyUUID] = mapped_column(UUID(as_uuid=True), primary_key=True)
    slug: Mapped[str] = mapped_column(Text, unique=True)
    name: Mapped[str] = mapped_column(Text, unique=True)
    description: Mapped[str] = mapped_column(Text)
    trigger_phrases: Mapped[Optional[list[str]]] = mapped_column(ARRAY(Text), nullable=True)
    associated_files: Mapped[Optional[dict]] = mapped_column(Text, nullable=True)  # JSONB
    templates: Mapped[Optional[list[str]]] = mapped_column(ARRAY(Text), nullable=True)
    is_user_invocable: Mapped[bool] = mapped_column(Boolean, default=False)
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)
    specialties: Mapped[Optional[dict]] = mapped_column(Text, nullable=True)  # JSONB - for faculty agents
    shared_refs: Mapped[Optional[list[str]]] = mapped_column(ARRAY(Text), nullable=True)  # References to _shared/
    filesystem_path: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    folder_hash: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    last_synced_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Hierarchy columns (added in migration 055)
    parent_skill: Mapped[Optional[str]] = mapped_column(
        Text, ForeignKey(f"{SCHEMA}.skills.name", ondelete="SET NULL"), nullable=True
    )
    skill_type: Mapped[Optional[str]] = mapped_column(Text, nullable=True)  # faculty, router, specialty, standalone

    # One-to-one relationship back to agent
    agent: Mapped[Optional["Agent"]] = relationship(back_populates="skill")

    # Self-referential relationship for hierarchy
    parent: Mapped[Optional["Skill"]] = relationship(
        "Skill",
        remote_side=[name],
        foreign_keys=[parent_skill],
        backref="children",
    )

    def __repr__(self) -> str:
        return f"<Skill {self.slug}: {self.name}>"


# Backward compatibility alias
SkillDefinition = Skill
