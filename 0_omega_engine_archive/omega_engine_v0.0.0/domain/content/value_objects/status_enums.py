"""
--- yaml
title: status_enums
file_name: status_enums.py
file_location: ~/anomalon/anomalon_kernel/domain/content/value_objects/status_enums.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Content BC Status Enums.

Sprint 105: STORY-105-002 - Extracted from models/content.py
"""

import enum


class CourseStatus(enum.Enum):
    """Status values for courses."""

    DRAFT = "draft"
    ACTIVE = "active"
    ARCHIVED = "archived"


class LessonStatus(enum.Enum):
    """Status values for lessons."""

    OUTLINE = "outline"
    DRAFTED = "drafted"
    REVIEWED = "reviewed"
    PUBLISHED = "published"


class SectionStatus(enum.Enum):
    """Status values for sections."""

    DRAFT = "draft"
    SCRIPTED = "scripted"
    ANIMATED = "animated"
    PUBLISHED = "published"


class AtomStatus(enum.Enum):
    """Status values for content atoms."""

    SCRIPTED = "scripted"
    STORYBOARDED = "storyboarded"
    ANIMATED = "animated"
    RECORDED = "recorded"
    EDITED = "edited"
    PUBLISHED = "published"


class AtomPriority(enum.Enum):
    """Priority levels for content atoms."""

    P0 = "P0"  # Must have for launch
    P1 = "P1"  # Important
    P2 = "P2"  # Nice to have


class Platform(enum.Enum):
    """Target platforms for content."""

    TIKTOK = "tiktok"
    YOUTUBE_SHORT = "youtube_short"
    INSTAGRAM_REEL = "instagram_reel"
    YOUTUBE = "youtube"
    TWITTER = "twitter"
    INSTAGRAM_CAROUSEL = "instagram_carousel"


class AssetStatus(enum.Enum):
    """Status values for production assets."""

    PENDING = "pending"
    RENDERING = "rendering"
    COMPLETE = "complete"
    FAILED = "failed"
