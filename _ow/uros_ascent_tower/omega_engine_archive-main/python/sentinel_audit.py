"""
--- yaml
title: sentinel_audit
file_name: sentinel_audit.py
file_location: ~/anomalon/anomalon_kernel/domain/orchestration/entities/sentinel_audit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

SentinelAudit Entity.

An independent audit of a mission or report.

Sprint 105: STORY-105-003
"""

from __future__ import annotations

import uuid
from datetime import datetime
from typing import TYPE_CHECKING, Any

from sqlalchemy import JSON, DateTime, ForeignKey, Integer, Numeric, String
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.domain.shared_kernel import Base

if TYPE_CHECKING:
    from backend.domain.orchestration.aggregates.mission import Mission

ORCHESTRATION_SCHEMA = "orchestration"


class SentinelAudit(Base):
    """An independent audit of a mission or report."""

    __tablename__ = "sentinel_audits"
    __table_args__ = {"schema": ORCHESTRATION_SCHEMA}

    audit_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    mission_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{ORCHESTRATION_SCHEMA}.missions.mission_id"),
        nullable=False,
    )

    sentinel_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), default=uuid.uuid4)
    persona_version: Mapped[str] = mapped_column(String(50))  # For tracking rotation

    # Calibration Metrics (Requirement 1.3)
    epistemic_score: Mapped[float] = mapped_column(Numeric(4, 3))
    brier_score: Mapped[float | None] = mapped_column(Numeric(4, 3))
    confidence: Mapped[float] = mapped_column(Numeric(4, 3))

    findings: Mapped[dict[str, Any]] = mapped_column(JSON, nullable=False)
    is_compromised: Mapped[bool] = mapped_column(Integer, default=0)  # Flag for high anomaly

    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    mission: Mapped[Mission] = relationship(back_populates="audits")
