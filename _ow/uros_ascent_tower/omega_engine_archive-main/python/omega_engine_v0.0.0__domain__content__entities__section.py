"""
--- yaml
title: section
file_name: section.py
file_location: ~/anomalon/anomalon_kernel/domain/content/entities/section.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Section Entity.

A subsection within a lesson.
Sections are the atomic teaching units that generate content atoms.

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
    from backend.domain.content.entities.atom import Atom
    from backend.domain.content.entities.lesson import Lesson

CONTENT_SCHEMA = "content"


class Section(Base):
    """A subsection within a lesson.

    Sections are the atomic teaching units that generate content atoms.
    Example: Lesson 001 has 84 sections (1.01 through 1.84).
    """

    __tablename__ = "sections"
    __table_args__ = (
        UniqueConstraint("lesson_id", "section_number"),
        {"schema": CONTENT_SCHEMA},
    )

    section_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    lesson_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{CONTENT_SCHEMA}.lessons.lesson_id", ondelete="CASCADE"),
        nullable=False,
    )
    section_number: Mapped[Decimal] = mapped_column(Numeric(5, 2), nullable=False)  # 1.01, 1.02, etc.
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    core_concept: Mapped[str | None] = mapped_column(Text, nullable=True)
    duration_minutes: Mapped[int] = mapped_column(Integer, default=15)
    source_file: Mapped[str | None] = mapped_column(Text, nullable=True)
    status: Mapped[str] = mapped_column(String(50), default="draft")
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    lesson: Mapped[Lesson] = relationship(back_populates="sections")
    atoms: Mapped[list[Atom]] = relationship(back_populates="section", cascade="all, delete-orphan")
