"""
--- yaml
title: mission
file_name: mission.py
file_location: ~/anomalon/anomalon_kernel/domain/orchestration/aggregates/mission.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Mission Aggregate Root.

A high-level swarm mission.
Coordinates 1->2->4->N hierarchy context.

Sprint 105: STORY-105-003
"""

from __future__ import annotations

import uuid
from datetime import datetime
from typing import TYPE_CHECKING

from sqlalchemy import DateTime, Enum, Integer, Numeric, String, Text
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.domain.orchestration.value_objects.status_enums import MissionStatus
from backend.domain.shared_kernel import Base

if TYPE_CHECKING:
    from backend.domain.orchestration.entities.agent_report import AgentReport
    from backend.domain.orchestration.entities.sentinel_audit import SentinelAudit

ORCHESTRATION_SCHEMA = "orchestration"


class Mission(Base):
    """A high-level swarm mission."""

    __tablename__ = "missions"
    __table_args__ = {"schema": ORCHESTRATION_SCHEMA}

    mission_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    objective: Mapped[str] = mapped_column(Text, nullable=False)

    # 1->2->4->N Hierarchy context
    council_level: Mapped[int] = mapped_column(Integer, default=3)
    origin_sprint: Mapped[str | None] = mapped_column(String(50))

    status: Mapped[MissionStatus] = mapped_column(Enum(MissionStatus), default=MissionStatus.PENDING)

    # Unitary State Basis (Sum must be 1.0 conceptually)
    p_movement: Mapped[float] = mapped_column(Numeric(4, 3), default=0.33)
    p_gravity: Mapped[float] = mapped_column(Numeric(4, 3), default=0.33)
    p_absurdity: Mapped[float] = mapped_column(Numeric(4, 3), default=0.34)

    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    reports: Mapped[list[AgentReport]] = relationship(back_populates="mission", cascade="all, delete-orphan")
    audits: Mapped[list[SentinelAudit]] = relationship(back_populates="mission", cascade="all, delete-orphan")
