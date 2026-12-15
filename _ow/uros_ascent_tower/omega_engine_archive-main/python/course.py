"""
--- yaml
title: course
file_name: course.py
file_location: ~/anomalon/anomalon_kernel/domain/content/aggregates/course.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Course Aggregate Root.

The Course is the aggregate root for the Content bounded context.
All access to Units, Lessons, Sections, and Atoms goes through Course.

Sprint 105: STORY-105-002 - Extracted from models/content.py
"""

from __future__ import annotations

import uuid
from datetime import datetime
from typing import TYPE_CHECKING

from sqlalchemy import DateTime, String, Text
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.domain.shared_kernel import Base

if TYPE_CHECKING:
    from backend.domain.content.entities.unit import Unit

# Schema name for all content tables
CONTENT_SCHEMA = "content"


class Course(Base):
    """A course in the content pipeline.

    Example: "Triangle to Everything" - the main physics course.

    This is the AGGREGATE ROOT for the Content BC.
    All access to child entities (Unit, Lesson, Section, Atom) should go through Course.
    """

    __tablename__ = "courses"
    __table_args__ = {"schema": CONTENT_SCHEMA}

    course_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    slug: Mapped[str] = mapped_column(String(100), unique=True, nullable=False)
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    description: Mapped[str | None] = mapped_column(Text, nullable=True)
    status: Mapped[str] = mapped_column(String(50), default="draft")
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    units: Mapped[list[Unit]] = relationship(back_populates="course", cascade="all, delete-orphan")
