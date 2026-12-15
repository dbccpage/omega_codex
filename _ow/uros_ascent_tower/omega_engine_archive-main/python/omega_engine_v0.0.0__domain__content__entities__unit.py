"""
--- yaml
title: unit
file_name: unit.py
file_location: ~/anomalon/anomalon_kernel/domain/content/entities/unit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Unit Entity.

A major section (unit) within a course.
Units group related lessons together.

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
    from backend.domain.content.aggregates.course import Course
    from backend.domain.content.entities.lesson import Lesson

CONTENT_SCHEMA = "content"


class Unit(Base):
    """A major section (unit) within a course.

    Units group related lessons together.
    """

    __tablename__ = "units"
    __table_args__ = (
        UniqueConstraint("course_id", "unit_number"),
        {"schema": CONTENT_SCHEMA},
    )

    unit_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    course_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{CONTENT_SCHEMA}.courses.course_id", ondelete="CASCADE"),
        nullable=False,
    )
    unit_number: Mapped[int] = mapped_column(Integer, nullable=False)
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    description: Mapped[str | None] = mapped_column(Text, nullable=True)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    # Relationships
    course: Mapped[Course] = relationship(back_populates="units")
    lessons: Mapped[list[Lesson]] = relationship(back_populates="unit", cascade="all, delete-orphan")
