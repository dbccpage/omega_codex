"""
--- yaml
title: engagement_history
file_name: engagement_history.py
file_location: ~/anomalon/anomalon_kernel/domain/content/entities/engagement_history.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

EngagementHistory Entity.

Historical engagement metrics for trend analysis.

Sprint 105: STORY-105-002 - Extracted from models/content.py
"""

from __future__ import annotations

import uuid
from datetime import datetime
from decimal import Decimal
from typing import TYPE_CHECKING

from sqlalchemy import DateTime, ForeignKey, Integer, Numeric
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.domain.shared_kernel import Base

if TYPE_CHECKING:
    from backend.domain.content.entities.atom import Atom

CONTENT_SCHEMA = "content"


class EngagementHistory(Base):
    """Historical engagement metrics for trend analysis."""

    __tablename__ = "engagement_history"
    __table_args__ = {"schema": CONTENT_SCHEMA}

    id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    atom_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{CONTENT_SCHEMA}.atoms.atom_id", ondelete="CASCADE"),
        nullable=False,
    )
    recorded_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    views: Mapped[int | None] = mapped_column(Integer, nullable=True)
    likes: Mapped[int | None] = mapped_column(Integer, nullable=True)
    comments: Mapped[int | None] = mapped_column(Integer, nullable=True)
    shares: Mapped[int | None] = mapped_column(Integer, nullable=True)
    completion_rate: Mapped[Decimal | None] = mapped_column(Numeric(5, 4), nullable=True)

    # Relationships
    atom: Mapped[Atom] = relationship(back_populates="engagement_history")
