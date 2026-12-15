"""
--- yaml
title: lesson
file_name: lesson.py
file_location: ~/anomalon/anomalon_kernel/domain/content/entities/lesson.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Lesson Entity.

An individual lesson within a unit.
Lessons contain the main educational content and are divided into sections.

Sprint 105: STORY-105-002 - Extracted from models/content.py
"""

from __future__ import annotations

import uuid
from datetime import datetime
from typing import TYPE_CHECKING

from sqlalchemy import DateTime, ForeignKey, Integer, String, Text, UniqueConstraint
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.domain.shared_kernel import Base

if TYPE_CHECKING:
    from backend.domain.content.entities.section import Section
    from backend.domain.content.entities.unit import Unit

CONTENT_SCHEMA = "content"


class Lesson(Base):
    """An individual lesson within a unit.

    Lessons contain the main educational content and are divided into sections.
    """

    __tablename__ = "lessons"
    __table_args__ = (
        UniqueConstraint("unit_id", "lesson_number"),
        {"schema": CONTENT_SCHEMA},
    )

    lesson_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    unit_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{CONTENT_SCHEMA}.units.unit_id", ondelete="CASCADE"),
        nullable=False,
    )
    lesson_number: Mapped[int] = mapped_column(Integer, nullable=False)
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    core_concept: Mapped[str | None] = mapped_column(Text, nullable=True)
    hook_angle: Mapped[str | None] = mapped_column(String(500), nullable=True)
    duration_minutes: Mapped[int | None] = mapped_column(Integer, nullable=True)
    source_path: Mapped[str | None] = mapped_column(Text, nullable=True)
    status: Mapped[str] = mapped_column(String(50), default="outline")
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    unit: Mapped[Unit] = relationship(back_populates="lessons")
    sections: Mapped[list[Section]] = relationship(back_populates="lesson", cascade="all, delete-orphan")
