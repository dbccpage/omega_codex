"""Content Bounded Context.

This folder contains the domain model for the Education Content Pipeline.
It follows the Aggregate Root pattern with Course as the root.

Sprint 105: STORY-105-002
"""

from backend.domain.content.aggregates.course import Course
from backend.domain.content.entities.asset import Asset
from backend.domain.content.entities.atom import Atom
from backend.domain.content.entities.engagement_history import EngagementHistory
from backend.domain.content.entities.lesson import Lesson
from backend.domain.content.entities.section import Section
from backend.domain.content.entities.unit import Unit
from backend.domain.content.value_objects.atom_type import AtomType
from backend.domain.content.value_objects.status_enums import (
    AssetStatus,
    AtomPriority,
    AtomStatus,
    CourseStatus,
    LessonStatus,
    Platform,
    SectionStatus,
)

__all__ = [
    # Aggregate Root
    "Course",
    # Entities
    "Unit",
    "Lesson",
    "Section",
    "Atom",
    "Asset",
    "EngagementHistory",
    # Value Objects
    "AtomType",
    "CourseStatus",
    "LessonStatus",
    "SectionStatus",
    "AtomStatus",
    "AtomPriority",
    "Platform",
    "AssetStatus",
]
