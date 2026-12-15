"""
--- yaml
title: value_objects
file_name: value_objects.py
file_location: ~/anomalon/anomalon_kernel/agents/content/domain/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Value objects for Content Factory domain.

Immutable value types used throughout the content pipeline.
"""

from dataclasses import dataclass
from datetime import datetime
from enum import Enum
from typing import NewType
from uuid import UUID

# Strong typing for content IDs
ContentId = NewType("ContentId", UUID)
OutputId = NewType("OutputId", UUID)


class SourceType(str, Enum):
    """Types of content sources."""

    TRIANGLES = "triangles"
    SADC = "sadc"
    ERC = "erc"
    URL = "url"


class ContentStatus(str, Enum):
    """Content pipeline status."""

    CREATED = "created"
    DRAFTING = "drafting"
    BIAS_CHECK = "bias_check"
    SEO_CHECK = "seo_check"
    LATEX_CHECK = "latex_check"
    READY = "ready"
    PUBLISHING = "publishing"
    PUBLISHED = "published"
    FAILED = "failed"


class OutputFormat(str, Enum):
    """Content output formats."""

    BLOG_POST = "blog_post"
    VIDEO_SCRIPT = "video_script"
    COURSE_LESSON = "course_lesson"
    TIKTOK_SHORT = "tiktok_short"


class PublishTarget(str, Enum):
    """Publishing targets."""

    HUGO = "hugo"
    WORDPRESS = "wordpress"
    YOUTUBE = "youtube"
    TIKTOK = "tiktok"


@dataclass(frozen=True)
class BiasCheckResult:
    """Result of bias detection analysis.

    Attributes:
        passed: Whether content passed bias check
        score: Bias score (0.0 = no bias, 1.0 = highly biased)
        findings: List of bias findings
        checked_at: Timestamp of check
    """

    passed: bool
    score: float
    findings: list[str]
    checked_at: datetime

    def to_dict(self) -> dict:
        """Convert to dictionary for JSON serialization."""
        return {
            "passed": self.passed,
            "score": self.score,
            "findings": self.findings,
            "checked_at": self.checked_at.isoformat(),
        }


@dataclass(frozen=True)
class LaTeXValidationResult:
    """Result of LaTeX validation.

    Attributes:
        valid: Whether all LaTeX blocks are valid
        errors: List of validation errors
        blocks_checked: Number of LaTeX blocks checked
        validated_at: Timestamp of validation
    """

    valid: bool
    errors: list[str]
    blocks_checked: int
    validated_at: datetime

    def to_dict(self) -> dict:
        """Convert to dictionary for JSON serialization."""
        return {
            "valid": self.valid,
            "errors": self.errors,
            "blocks_checked": self.blocks_checked,
            "validated_at": self.validated_at.isoformat(),
        }


@dataclass(frozen=True)
class PublicationResult:
    """Result of publishing content.

    Attributes:
        success: Whether publication succeeded
        target: Publishing target
        url: Published content URL (if successful)
        error: Error message (if failed)
        published_at: Timestamp of publication
    """

    success: bool
    target: PublishTarget
    url: str | None
    error: str | None
    published_at: datetime

    def to_dict(self) -> dict:
        """Convert to dictionary for JSON serialization."""
        return {
            "success": self.success,
            "target": self.target.value,
            "url": self.url,
            "error": self.error,
            "published_at": self.published_at.isoformat(),
        }
