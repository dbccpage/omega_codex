"""FastAPI router for Education Engine operations.

This router provides endpoints for viewing educational content:
- Courses, Units, Lessons, Sections
- Content parts for social media distribution

Connects to the 'education' database with 'lessons' schema.
"""

from __future__ import annotations

import os
from uuid import UUID

from fastapi import APIRouter, HTTPException, Query
from pydantic import BaseModel
from sqlalchemy import create_engine, select
from sqlalchemy.orm import Session, sessionmaker

from backend.education.db import Course, Lesson, Section, Unit

router = APIRouter(prefix="/api/education", tags=["education"])

# Database connection for education database
_engine = None
_SessionLocal = None


def get_education_db() -> Session:
    """Get a database session for the education database."""
    global _engine, _SessionLocal
    if _engine is None:
        host = os.environ.get("PG_HOST", "localhost")
        port = os.environ.get("PG_PORT", "5432")
        user = os.environ.get("PG_USER", "postgres")
        password = os.environ.get("PG_PASSWORD", "password")
        database_url = f"postgresql+psycopg://{user}:{password}@{host}:{port}/education"
        _engine = create_engine(database_url)
        _SessionLocal = sessionmaker(bind=_engine)
    return _SessionLocal()


# ============================================================================
# Response Models
# ============================================================================


class CourseListItem(BaseModel):
    """Course summary for listing."""

    course_id: UUID
    course_code: str
    title: str
    language: str
    unit_count: int = 0


class UnitListItem(BaseModel):
    """Unit summary for listing."""

    unit_id: UUID
    unit_number: int
    title: str
    lesson_count: int = 0


class LessonListItem(BaseModel):
    """Lesson summary for listing."""

    lesson_id: UUID
    lesson_code: str
    lesson_number: int
    title: str
    section_count: int = 0


class SectionListItem(BaseModel):
    """Section summary for listing."""

    section_id: UUID
    section_code: str
    section_number: int
    title: str
    file_type: str


class ContentPart(BaseModel):
    """A distributable content part for social media."""

    part_type: str  # big_idea, definitions, diagram, exercise, summary
    title: str | None = None
    content: str
    character_count: int
    platform_fit: list[str]  # ["twitter", "instagram", "tiktok"]


class SectionDetail(BaseModel):
    """Full section detail with content and parts."""

    section_id: UUID
    section_code: str
    section_number: int
    title: str
    file_type: str

    # Hierarchy info
    lesson_code: str
    lesson_title: str
    unit_title: str
    course_title: str

    # Content
    content_raw: str
    content_sections: list[dict] | None = None

    # Extracted elements
    big_idea: str | None = None
    summary: str | None = None
    exercises: list[dict] | None = None
    lexicon: list[dict] | None = None

    # Navigation
    prev_section_code: str | None = None
    next_section_code: str | None = None

    # Distributable parts
    parts: list[ContentPart] = []


# ============================================================================
# Parts Extractor
# ============================================================================


def extract_content_parts(section: Section) -> list[ContentPart]:
    """Extract distributable content parts from a section.

    Maps content_sections to social media distribution parts:
    - big_idea → intro or first content section
    - definitions → content sections with definition keywords
    - diagram → content sections with ASCII art (``` blocks)
    - exercise → exercises
    - summary → summary section

    Args:
        section: Section ORM model with content_sections JSONB.

    Returns:
        List of ContentPart objects for social media distribution.
    """
    parts: list[ContentPart] = []

    # Big Idea - from big_idea field or intro section
    if section.big_idea:
        parts.append(
            ContentPart(
                part_type="big_idea",
                title="Big Idea",
                content=section.big_idea,
                character_count=len(section.big_idea),
                platform_fit=["twitter", "linkedin"] if len(section.big_idea) <= 280 else ["linkedin", "blog"],
            )
        )

    # Process content_sections
    if section.content_sections:
        for cs in section.content_sections:
            cs_type = cs.get("type", "") or ""
            cs_title = cs.get("title", "") or ""
            cs_content = cs.get("content", "") or ""

            # Definitions - look for lexicon/definition content
            if "definition" in cs_title.lower() or "lexicon" in cs_title.lower():
                parts.append(
                    ContentPart(
                        part_type="definitions",
                        title=cs_title,
                        content=cs_content,
                        character_count=len(cs_content),
                        platform_fit=["twitter_thread", "linkedin"],
                    )
                )

            # Diagrams - content with code blocks (ASCII art)
            elif "```" in cs_content or cs_type == "diagram":
                parts.append(
                    ContentPart(
                        part_type="diagram",
                        title=cs_title or "Diagram",
                        content=cs_content,
                        character_count=len(cs_content),
                        platform_fit=["image_post", "instagram"],
                    )
                )

    # Exercises
    if section.exercises:
        for i, exercise in enumerate(section.exercises):
            ex_content = exercise.get("question", "") or exercise.get("content", "") or exercise.get("text", "")
            parts.append(
                ContentPart(
                    part_type="exercise",
                    title=f"Exercise {i + 1}",
                    content=ex_content,
                    character_count=len(ex_content),
                    platform_fit=["engagement_post", "instagram_story"],
                )
            )

    # Summary
    if section.summary:
        parts.append(
            ContentPart(
                part_type="summary",
                title="Summary",
                content=section.summary,
                character_count=len(section.summary),
                platform_fit=["twitter", "linkedin", "closing_post"],
            )
        )

    return parts


# ============================================================================
# Endpoints
# ============================================================================


@router.get("/health")
async def health_check() -> dict[str, str]:
    """Health check for education API."""
    return {"status": "healthy", "service": "education-engine"}


# --- Courses ---


@router.get("/courses", response_model=list[CourseListItem])
async def list_courses() -> list[CourseListItem]:
    """List all courses."""
    db = get_education_db()
    try:
        courses = db.execute(select(Course)).scalars().all()
        return [
            CourseListItem(
                course_id=c.course_id,
                course_code=c.course_code,
                title=c.title,
                language=c.language,
                unit_count=len(c.units) if c.units else 0,
            )
            for c in courses
        ]
    finally:
        db.close()


@router.get("/courses/{course_code}/units", response_model=list[UnitListItem])
async def list_units(course_code: str) -> list[UnitListItem]:
    """List units for a course."""
    db = get_education_db()
    try:
        course = db.execute(select(Course).where(Course.course_code == course_code)).scalar_one_or_none()
        if not course:
            raise HTTPException(status_code=404, detail=f"Course {course_code} not found")

        return [
            UnitListItem(
                unit_id=u.unit_id,
                unit_number=u.unit_number,
                title=u.title,
                lesson_count=len(u.lessons) if u.lessons else 0,
            )
            for u in sorted(course.units, key=lambda x: x.unit_number)
        ]
    finally:
        db.close()


# --- Lessons ---


@router.get("/lessons", response_model=list[LessonListItem])
async def list_lessons(
    course_code: str | None = Query(None, description="Filter by course code"),
    limit: int = Query(50, ge=1, le=500),
) -> list[LessonListItem]:
    """List lessons with optional filtering."""
    db = get_education_db()
    try:
        stmt = select(Lesson)
        if course_code:
            stmt = stmt.join(Unit).join(Course).where(Course.course_code == course_code)
        stmt = stmt.order_by(Lesson.lesson_code).limit(limit)

        lessons = db.execute(stmt).scalars().all()
        return [
            LessonListItem(
                lesson_id=lesson.lesson_id,
                lesson_code=lesson.lesson_code,
                lesson_number=lesson.lesson_number,
                title=lesson.title,
                section_count=len(lesson.sections) if lesson.sections else 0,
            )
            for lesson in lessons
        ]
    finally:
        db.close()


@router.get("/lessons/{lesson_code}/sections", response_model=list[SectionListItem])
async def list_sections(lesson_code: str) -> list[SectionListItem]:
    """List sections for a lesson."""
    db = get_education_db()
    try:
        lesson = db.execute(select(Lesson).where(Lesson.lesson_code == lesson_code)).scalar_one_or_none()
        if not lesson:
            raise HTTPException(status_code=404, detail=f"Lesson {lesson_code} not found")

        return [
            SectionListItem(
                section_id=s.section_id,
                section_code=s.section_code,
                section_number=s.section_number,
                title=s.title,
                file_type=s.file_type,
            )
            for s in sorted(lesson.sections, key=lambda x: x.section_number)
        ]
    finally:
        db.close()


# --- Sections ---


@router.get("/sections/{section_code}", response_model=SectionDetail)
async def get_section(section_code: str) -> SectionDetail:
    """Get full section detail with content and parts.

    This is the main endpoint for the lesson viewer UI.

    Args:
        section_code: Section code (e.g., "001.01")

    Returns:
        Section with full content, extracted elements, and distributable parts.
    """
    db = get_education_db()
    try:
        section = db.execute(select(Section).where(Section.section_code == section_code)).scalar_one_or_none()
        if not section:
            raise HTTPException(status_code=404, detail=f"Section {section_code} not found")

        # Get hierarchy info
        lesson = section.lesson
        unit = lesson.unit
        course = unit.course

        # Extract distributable parts
        parts = extract_content_parts(section)

        return SectionDetail(
            section_id=section.section_id,
            section_code=section.section_code,
            section_number=section.section_number,
            title=section.title,
            file_type=section.file_type,
            lesson_code=lesson.lesson_code,
            lesson_title=lesson.title,
            unit_title=unit.title,
            course_title=course.title,
            content_raw=section.content_raw,
            content_sections=section.content_sections,  # type: ignore[arg-type]
            big_idea=section.big_idea,
            summary=section.summary,
            exercises=section.exercises,
            lexicon=section.lexicon,
            prev_section_code=section.prev_section_code,
            next_section_code=section.next_section_code,
            parts=parts,
        )
    finally:
        db.close()


@router.get("/sections/{section_code}/parts", response_model=list[ContentPart])
async def get_section_parts(section_code: str) -> list[ContentPart]:
    """Get distributable content parts for a section.

    Returns content split into parts suitable for social media distribution.

    Args:
        section_code: Section code (e.g., "001.01")

    Returns:
        List of content parts with character counts and platform fit.
    """
    db = get_education_db()
    try:
        section = db.execute(select(Section).where(Section.section_code == section_code)).scalar_one_or_none()
        if not section:
            raise HTTPException(status_code=404, detail=f"Section {section_code} not found")

        return extract_content_parts(section)
    finally:
        db.close()
