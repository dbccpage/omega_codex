"""
--- yaml
title: db
file_name: db.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Education Engine database configuration and models.

Schema: lessons
Tables: courses, units, lessons, sections
"""

import uuid
from datetime import datetime
from typing import Optional

from sqlalchemy import (
    DateTime,
    ForeignKey,
    Index,
    Integer,
    String,
    Text,
    UniqueConstraint,
)
from sqlalchemy.dialects.postgresql import JSONB, UUID
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.models.service_base import Base

# Schema name for all education tables
LESSONS_SCHEMA = "lessons"


class Course(Base):
    """A course contains multiple units.

    Example: "Quantum Mechanics Through Triangles"
    """

    __tablename__ = "courses"
    __table_args__ = {"schema": LESSONS_SCHEMA}

    course_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    course_code: Mapped[str] = mapped_column(String(50), unique=True, nullable=False)
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    description: Mapped[Optional[str]] = mapped_column(Text)
    language: Mapped[str] = mapped_column(String(10), default="en")
    metadata_: Mapped[Optional[dict]] = mapped_column("metadata", JSONB)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    units: Mapped[list["Unit"]] = relationship("Unit", back_populates="course")


class Unit(Base):
    """A unit contains multiple lessons within a course.

    Example: "Part I - The Relational Foundation"
    """

    __tablename__ = "units"
    __table_args__ = (
        UniqueConstraint("course_id", "unit_number", name="uq_unit_course_number"),
        {"schema": LESSONS_SCHEMA},
    )

    unit_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    course_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{LESSONS_SCHEMA}.courses.course_id", ondelete="CASCADE"),
        nullable=False,
    )
    unit_number: Mapped[int] = mapped_column(Integer, nullable=False)
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    description: Mapped[Optional[str]] = mapped_column(Text)
    metadata_: Mapped[Optional[dict]] = mapped_column("metadata", JSONB)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    course: Mapped["Course"] = relationship("Course", back_populates="units")
    lessons: Mapped[list["Lesson"]] = relationship("Lesson", back_populates="unit")


class Lesson(Base):
    """A lesson contains multiple sections.

    Example: "Lesson 1 - What Is a Triangle?"
    """

    __tablename__ = "lessons"
    __table_args__ = (
        UniqueConstraint("unit_id", "lesson_number", name="uq_lesson_unit_number"),
        Index("ix_lessons_lesson_code", "lesson_code"),
        {"schema": LESSONS_SCHEMA},
    )

    lesson_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    unit_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{LESSONS_SCHEMA}.units.unit_id", ondelete="CASCADE"),
        nullable=False,
    )
    lesson_number: Mapped[int] = mapped_column(Integer, nullable=False)
    lesson_code: Mapped[str] = mapped_column(String(20), unique=True, nullable=False)  # e.g., "001"
    title: Mapped[str] = mapped_column(String(255), nullable=False)
    theme: Mapped[Optional[str]] = mapped_column(Text)
    duration_hours: Mapped[Optional[int]] = mapped_column(Integer)
    lexicon: Mapped[Optional[list]] = mapped_column(JSONB)  # List of key terms
    learning_objectives: Mapped[Optional[list]] = mapped_column(JSONB)
    physical_anchors: Mapped[Optional[list]] = mapped_column(JSONB)
    one_minute_summary: Mapped[Optional[str]] = mapped_column(Text)
    metadata_: Mapped[Optional[dict]] = mapped_column("metadata", JSONB)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    unit: Mapped["Unit"] = relationship("Unit", back_populates="lessons")
    sections: Mapped[list["Section"]] = relationship("Section", back_populates="lesson")


class Section(Base):
    """A section is the atomic unit of educational content.

    Example: "1.06 - Why Triangles Are Rigid"
    """

    __tablename__ = "sections"
    __table_args__ = (
        UniqueConstraint("lesson_id", "section_number", name="uq_section_lesson_number"),
        Index("ix_sections_section_code", "section_code"),
        Index("ix_sections_file_type", "file_type"),
        {"schema": LESSONS_SCHEMA},
    )

    section_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    lesson_id: Mapped[uuid.UUID] = mapped_column(
        UUID(as_uuid=True),
        ForeignKey(f"{LESSONS_SCHEMA}.lessons.lesson_id", ondelete="CASCADE"),
        nullable=False,
    )
    section_number: Mapped[int] = mapped_column(Integer, nullable=False)  # e.g., 6 for "1.06"
    section_code: Mapped[str] = mapped_column(String(20), unique=True, nullable=False)  # e.g., "001.06"
    title: Mapped[str] = mapped_column(String(255), nullable=False)

    # File type: section, master_outline, handout, reference, social_hooks
    file_type: Mapped[str] = mapped_column(String(50), default="section")

    # Metadata from frontmatter
    part_number: Mapped[Optional[int]] = mapped_column(Integer)
    part_title: Mapped[Optional[str]] = mapped_column(String(255))
    duration_minutes: Mapped[Optional[int]] = mapped_column(Integer)

    # Content
    content_raw: Mapped[str] = mapped_column(Text, nullable=False)  # Full markdown
    content_sections: Mapped[Optional[dict]] = mapped_column(JSONB)  # Parsed sections as JSON

    # Extracted elements
    big_idea: Mapped[Optional[str]] = mapped_column(Text)
    summary: Mapped[Optional[str]] = mapped_column(Text)
    lexicon: Mapped[Optional[list]] = mapped_column(JSONB)
    exercises: Mapped[Optional[list]] = mapped_column(JSONB)
    precision_notes: Mapped[Optional[list]] = mapped_column(JSONB)
    physics_anchor: Mapped[Optional[str]] = mapped_column(Text)

    # Navigation
    next_section_code: Mapped[Optional[str]] = mapped_column(String(20))
    prev_section_code: Mapped[Optional[str]] = mapped_column(String(20))

    # Source file info
    source_file: Mapped[Optional[str]] = mapped_column(String(500))
    source_hash: Mapped[Optional[str]] = mapped_column(String(64))  # SHA-256

    metadata_: Mapped[Optional[dict]] = mapped_column("metadata", JSONB)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    lesson: Mapped["Lesson"] = relationship("Lesson", back_populates="sections")
