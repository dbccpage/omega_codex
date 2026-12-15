"""
--- yaml
title: atom
file_name: atom.py
file_location: ~/anomalon/anomalon_kernel/domain/content/entities/atom.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Atom Entity.

A content atom - the smallest publishable unit.
Each section generates 7 atoms (A-G).

Sprint 105: STORY-105-002 - Extracted from models/content.py
"""

from __future__ import annotations

import uuid
from datetime import datetime
from decimal import Decimal
from typing import TYPE_CHECKING

from sqlalchemy import DateTime, ForeignKey, Integer, Numeric, String, Text, UniqueConstraint
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.domain.shared_kernel import Base

if TYPE_CHECKING:
    from backend.domain.content.entities.engagement_history import EngagementHistory
    from backend.domain.content.entities.section import Section

CONTENT_SCHEMA = "content"


class Atom(Base):
    """A content atom - the smallest publishable unit.

    Each section generates 7 atoms (A-G):
    - A: Hook (cognitive dissonance opener)
    - B: Visual Proof (satisfying animation)
    - C: Mind Blow (counterintuitive reveal)
    - D: Story (historical/narrative angle)
    - E: Challenge (interactive puzzle)
    - F: Explainer (full concept breakdown)
    - G: Thread (text-based breakdown)
    """

    __tablename__ = "atoms"
    __table_args__ = (
        UniqueConstraint("section_id", "atom_type"),
        {"schema": CONTENT_SCHEMA},
    )

    atom_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    section_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{CONTENT_SCHEMA}.sections.section_id", ondelete="CASCADE"),
        nullable=False,
    )

    # Atom identification
    atom_type: Mapped[str] = mapped_column(String(50), nullable=False)
    atom_letter: Mapped[str] = mapped_column(String(1), nullable=False)

    # Content
    title: Mapped[str | None] = mapped_column(String(255), nullable=True)
    script: Mapped[str | None] = mapped_column(Text, nullable=True)
    visual_notes: Mapped[str | None] = mapped_column(Text, nullable=True)
    hook_text: Mapped[str | None] = mapped_column(String(500), nullable=True)
    cta_text: Mapped[str | None] = mapped_column(String(255), nullable=True)

    # Platform targeting
    platform: Mapped[str] = mapped_column(String(50), nullable=False)
    format: Mapped[str | None] = mapped_column(String(50), nullable=True)
    duration_seconds: Mapped[int | None] = mapped_column(Integer, nullable=True)

    # Production tracking
    status: Mapped[str] = mapped_column(String(50), default="scripted")
    priority: Mapped[str] = mapped_column(String(10), default="P1")
    assigned_to: Mapped[str | None] = mapped_column(String(100), nullable=True)

    # Published tracking
    published_url: Mapped[str | None] = mapped_column(Text, nullable=True)
    published_at: Mapped[datetime | None] = mapped_column(DateTime, nullable=True)

    # Engagement metrics
    views: Mapped[int] = mapped_column(Integer, default=0)
    likes: Mapped[int] = mapped_column(Integer, default=0)
    comments: Mapped[int] = mapped_column(Integer, default=0)
    shares: Mapped[int] = mapped_column(Integer, default=0)
    completion_rate: Mapped[Decimal | None] = mapped_column(Numeric(5, 4), nullable=True)

    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    section: Mapped[Section] = relationship(back_populates="atoms")
    engagement_history: Mapped[list[EngagementHistory]] = relationship(back_populates="atom")
