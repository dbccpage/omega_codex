"""
--- yaml
title: agent_report
file_name: agent_report.py
file_location: ~/anomalon/anomalon_kernel/domain/orchestration/entities/agent_report.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

AgentReport Entity.

A cryptographically signed report from an individual agent.

Sprint 105: STORY-105-003
"""

from __future__ import annotations

import uuid
from datetime import datetime
from typing import TYPE_CHECKING, Any

from sqlalchemy import JSON, DateTime, Enum, ForeignKey, String, Text
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.domain.orchestration.value_objects.status_enums import ReportType
from backend.domain.shared_kernel import Base

if TYPE_CHECKING:
    from backend.domain.orchestration.aggregates.mission import Mission

ORCHESTRATION_SCHEMA = "orchestration"


class AgentReport(Base):
    """A cryptographically signed report from an individual agent."""

    __tablename__ = "agent_reports"
    __table_args__ = {"schema": ORCHESTRATION_SCHEMA}

    report_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    mission_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{ORCHESTRATION_SCHEMA}.missions.mission_id"),
        nullable=False,
    )

    agent_code: Mapped[str] = mapped_column(String(100), nullable=False)
    report_type: Mapped[ReportType] = mapped_column(Enum(ReportType), default=ReportType.EXECUTION)

    # Content and Provenance
    content: Mapped[dict[str, Any]] = mapped_column(JSON, nullable=False)
    evidence_hashes: Mapped[list[str]] = mapped_column(JSON, default=[])  # SHA-256 links

    # Cryptographic Signature (Requirement 1.5)
    signature: Mapped[str] = mapped_column(Text, nullable=False)  # Ed25519 or equivalent
    public_key: Mapped[str | None] = mapped_column(Text)

    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    mission: Mapped[Mission] = relationship(back_populates="reports")
