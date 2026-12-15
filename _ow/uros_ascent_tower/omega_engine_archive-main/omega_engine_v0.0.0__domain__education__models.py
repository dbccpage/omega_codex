"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/domain/education/
status: Crystallized
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
lambda_id: LAMBDA-EDU-DOMAIN-001
---

Education domain models.

Two orthogonal classification systems:
  - PedagogicalMode (A-G): HOW a concept is taught (concept, example, exercise...)
  - ContentAtomType (A-G): WHAT format it takes (TikTok hook, YouTube explainer...)

These are NOT the same axis. A "concept" (PedagogicalMode.A) can be delivered
as a "hook" (ContentAtomType.A) or an "explainer" (ContentAtomType.F).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Optional


class PedagogicalMode(Enum):
    """The 7 Pedagogical Modes (A-G) for lesson content atoms.

    Axis: HOW a concept is taught.
    Reference: LAMBDA-EDU-DOMAIN-001
    """

    A_CONCEPT = "concept"
    B_EXAMPLE = "example"
    C_EXERCISE = "exercise"
    D_REFLECTION = "reflection"
    E_APPLICATION = "application"
    F_EXTENSIONS = "extensions"
    G_REFERENCE = "reference"


class ContentAtomType(Enum):
    """The 7 Content Atom Types (A-G) for platform-specific output.

    Axis: WHAT format the content takes.
    Maps to: education_handlers.ATOM_TYPES
    """

    A_HOOK = "hook"              # TikTok, 15s
    B_VISUAL_PROOF = "visual_proof"  # Instagram Reel, 45s
    C_MIND_BLOW = "mind_blow"    # TikTok, 30s
    D_STORY = "story"            # YouTube, 180s
    E_CHALLENGE = "challenge"    # Instagram Carousel, 60s
    F_EXPLAINER = "explainer"    # YouTube, 480s
    G_THREAD = "thread"          # Twitter, variable


class LessonStatus(Enum):
    """Lifecycle status of a lesson."""

    DRAFT = "draft"
    REVIEW = "review"
    PUBLISHED = "published"
    FROZEN = "frozen"
    ARCHIVED = "archived"


@dataclass(frozen=True, slots=True)
class LessonAtom:
    """Minimal representation of a lesson content atom.

    Strictly enforces one of the 7 Pedagogical Modes (A-G).
    """

    atom_id: str
    atom_type: PedagogicalMode
    title: str
    status: LessonStatus = LessonStatus.DRAFT


@dataclass(frozen=True, slots=True)
class StudentState:
    """Hunger–Fear–Desire coordinates in the epistemic simplex."""

    hunger: float
    fear: float
    desire: float

    def distance_to(self, other: StudentState) -> float:
        """Euclidean distance in HFD space."""
        import math
        return math.sqrt(
            (self.hunger - other.hunger) ** 2 +
            (self.fear - other.fear) ** 2 +
            (self.desire - other.desire) ** 2
        )


@dataclass(slots=True)
class LessonSection:
    """A single micro-section (~5-6 minutes) within a lesson.

    Maps 1:1 to files like 001.35_dot_product.md
    """

    section_code: str          # e.g., "001.35"
    title: str                 # e.g., "The Dot Product"
    part_number: Optional[int] = None
    part_title: Optional[str] = None
    duration_minutes: float = 6.0
    big_idea: Optional[str] = None
    summary: Optional[str] = None
    physics_anchor: Optional[str] = None
    lexicon: list[dict] = field(default_factory=list)
    exercises: list[dict] = field(default_factory=list)
    content_raw: str = ""
    source_file: Optional[str] = None
    next_section_code: Optional[str] = None
    prev_section_code: Optional[str] = None


@dataclass(slots=True)
class LessonPlan:
    """A collection of sections forming a complete lesson.

    Target: ~100 micro-sections per lesson, each 5-6 minutes.
    """

    lesson_code: str           # e.g., "001"
    title: str                 # e.g., "What is a Triangle?"
    description: str = ""
    sections: list[LessonSection] = field(default_factory=list)
    atoms: list[LessonAtom] = field(default_factory=list)
    status: LessonStatus = LessonStatus.DRAFT
    subsection_target: int = 100
    blog_posts: list[str] = field(default_factory=list)  # Hugo post filenames

    @property
    def section_count(self) -> int:
        return len(self.sections)

    @property
    def completion_pct(self) -> float:
        if self.subsection_target == 0:
            return 0.0
        return min(100.0, self.section_count / self.subsection_target * 100)

    @property
    def total_duration_hours(self) -> float:
        return sum(s.duration_minutes for s in self.sections) / 60.0
