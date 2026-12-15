"""
--- yaml
title: education_handlers
file_name: education_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Education Engine tool handlers.

Handles: education_list_lessons, education_get_section, education_search_sections,
         education_generate_atoms, education_bridge_to_content

These tools query the education database (lessons schema) to retrieve
educational content for physics courses, and bridge to Content Factory for
Manim animation rendering.

STORY-040-006: EE-to-Content Bridge
"""

from __future__ import annotations

import json
import os
from typing import Any, Optional

from mcp.types import TextContent
from sqlalchemy import create_engine, or_, select
from sqlalchemy.orm import Session, sessionmaker

from anomalon_kernel.domain import Err, Ok, Result

from ..errors import (
    error_response,
    internal_error,
    invalid_value_error,
    not_found_error,
    required_field_error,
)

# Atom type definitions (A-G content atoms)
ATOM_TYPES: dict[str, dict[str, Any]] = {
    "A": {"type": "hook", "platform": "tiktok", "duration_seconds": 15},
    "B": {"type": "visual_proof", "platform": "instagram_reel", "duration_seconds": 45},
    "C": {"type": "mind_blow", "platform": "tiktok", "duration_seconds": 30},
    "D": {"type": "story", "platform": "youtube", "duration_seconds": 180},
    "E": {"type": "challenge", "platform": "instagram_carousel", "duration_seconds": 60},
    "F": {"type": "explainer", "platform": "youtube", "duration_seconds": 480},
    "G": {"type": "thread", "platform": "twitter", "duration_seconds": None},
}


# Lazy-loaded session factory for education database
_education_session_factory: Optional[sessionmaker] = None


def _get_database_url() -> str:
    """Build or retrieve the education database URL from environment.

    Uses EDUCATION_DATABASE_URL if set, otherwise falls back to
    component env vars (PG_HOST, PG_PORT, PG_USER, PG_PASSWORD).

    Returns:
        Database URL string.
    """
    url = os.environ.get("EDUCATION_DATABASE_URL", "")
    if url:
        return url

    host = os.environ.get("PG_HOST", "localhost")
    port = os.environ.get("PG_PORT", "5432")
    user = os.environ.get("PG_USER", "postgres")
    password = os.environ.get("PG_PASSWORD", "password")
    return f"postgresql://{user}:{password}@{host}:{port}/education"


def get_education_session() -> Session:
    """Get a database session for the education database.

    Returns:
        SQLAlchemy Session connected to education database.
    """
    global _education_session_factory

    if _education_session_factory is None:
        database_url = _get_database_url()
        engine = create_engine(database_url)
        _education_session_factory = sessionmaker(bind=engine)

    return _education_session_factory()


def _list_lessons_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for listing lessons, returning a Result.

    Args:
        arguments: Tool arguments containing course_code and optional unit_number.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from backend.education.db import Course, Lesson, Unit

    course_code = arguments.get("course_code", "QM_TRIANGLES")
    unit_number = arguments.get("unit_number")

    session = get_education_session()
    try:
        course_stmt = select(Course).where(Course.course_code == course_code)
        course = session.execute(course_stmt).scalar_one_or_none()

        if not course:
            return Ok(error_response(not_found_error("course", course_code, suggestions=["QM_TRIANGLES"])))

        if unit_number:
            unit_stmt = select(Unit).where(
                Unit.course_id == course.course_id,
                Unit.unit_number == unit_number,
            )
            unit = session.execute(unit_stmt).scalar_one_or_none()

            if not unit:
                return Ok(
                    error_response(
                        not_found_error("unit", str(unit_number), suggestions=["Try without unit filter"])
                    )
                )

            lesson_stmt = select(Lesson).where(Lesson.unit_id == unit.unit_id).order_by(Lesson.lesson_number)
        else:
            unit_ids_stmt = select(Unit.unit_id).where(Unit.course_id == course.course_id)
            unit_ids = [r[0] for r in session.execute(unit_ids_stmt).fetchall()]

            lesson_stmt = select(Lesson).where(Lesson.unit_id.in_(unit_ids)).order_by(Lesson.lesson_number)

        lessons = session.execute(lesson_stmt).scalars().all()

        if not lessons:
            return Ok(error_response(not_found_error("lessons", course_code, suggestions=["Import lessons first"])))

        output_lines = [
            f"# Lessons in {course.title}",
            f"**Course Code**: {course_code}",
            f"**Total Lessons**: {len(lessons)}",
            "",
        ]

        for lesson in lessons:
            obj_count = len(lesson.learning_objectives) if lesson.learning_objectives else 0
            output_lines.append(f"- **{lesson.lesson_code}**: {lesson.title} ({obj_count} objectives)")

        result = {
            "course_code": course_code,
            "course_title": course.title,
            "lesson_count": len(lessons),
            "lessons": [
                {
                    "lesson_code": lesson.lesson_code,
                    "title": lesson.title,
                    "learning_objectives": lesson.learning_objectives,
                    "one_minute_summary": lesson.one_minute_summary,
                }
                for lesson in lessons
            ],
        }

        return Ok([
            TextContent(type="text", text="\n".join(output_lines)),
            TextContent(type="text", text=f"\n```json\n{json.dumps(result, indent=2, default=str)}\n```"),
        ])

    except Exception as e:
        return Err(f"Database error listing lessons: {e}")
    finally:
        session.close()


async def handle_education_list_lessons(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle education_list_lessons tool call.

    Lists lessons in a course, optionally filtered by unit.

    Args:
        arguments: Tool arguments containing:
            - course_code: Course code to list lessons for
            - unit_number: (optional) Filter by unit number

    Returns:
        List of TextContent with lesson information
    """
    result = _list_lessons_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _get_section_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for getting a section, returning a Result.

    Args:
        arguments: Tool arguments containing section_code.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from backend.education.db import Section

    section_code = arguments.get("section_code")

    if not section_code:
        return Ok(error_response(required_field_error("section_code")))

    session = get_education_session()
    try:
        stmt = select(Section).where(Section.section_code == section_code)
        section = session.execute(stmt).scalar_one_or_none()

        if not section:
            return Ok(
                error_response(
                    not_found_error("section", section_code, suggestions=["Use education_list_lessons first"])
                )
            )

        output_lines = [
            f"# Section {section.section_code}: {section.title}",
            f"**Type**: {section.file_type}",
        ]

        if section.part_number:
            output_lines.append(f"**Part**: {section.part_number} - {section.part_title or ''}")

        if section.duration_minutes:
            output_lines.append(f"**Duration**: {section.duration_minutes} minutes")

        if section.big_idea:
            output_lines.append(f"\n## Big Idea\n{section.big_idea}")

        if section.summary:
            output_lines.append(f"\n## Summary\n{section.summary}")

        if section.physics_anchor:
            output_lines.append(f"\n## Physics Anchor\n{section.physics_anchor}")

        if section.lexicon:
            output_lines.append("\n## Lexicon")
            for entry in section.lexicon:
                output_lines.append(f"- **{entry.get('term', '')}**: {entry.get('definition', '')}")

        if section.exercises:
            output_lines.append("\n## Exercises")
            for ex in section.exercises:
                output_lines.append(f"{ex.get('number', '?')}. {ex.get('question', '')}")

        output_lines.append("\n## Full Content")
        output_lines.append("```markdown")
        output_lines.append(section.content_raw[:3000])
        if len(section.content_raw) > 3000:
            output_lines.append(f"\n... [truncated, {len(section.content_raw)} chars total]")
        output_lines.append("```")

        result = {
            "section_code": section.section_code,
            "title": section.title,
            "file_type": section.file_type,
            "part_number": section.part_number,
            "part_title": section.part_title,
            "duration_minutes": section.duration_minutes,
            "big_idea": section.big_idea,
            "summary": section.summary,
            "physics_anchor": section.physics_anchor,
            "lexicon": section.lexicon,
            "exercises": section.exercises,
            "source_file": section.source_file,
            "next_section_code": section.next_section_code,
            "prev_section_code": section.prev_section_code,
        }

        return Ok([
            TextContent(type="text", text="\n".join(output_lines)),
            TextContent(type="text", text=f"\n```json\n{json.dumps(result, indent=2, default=str)}\n```"),
        ])

    except Exception as e:
        return Err(f"Database error getting section: {e}")
    finally:
        session.close()


async def handle_education_get_section(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle education_get_section tool call.

    Gets full content of a specific section.

    Args:
        arguments: Tool arguments containing:
            - section_code: Section code (e.g., "001.06")

    Returns:
        List of TextContent with section content
    """
    result = _get_section_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _search_sections_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for searching sections, returning a Result.

    Args:
        arguments: Tool arguments containing query and optional limit.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from backend.education.db import Section

    query = arguments.get("query")
    limit = arguments.get("limit", 10)

    if not query:
        return Ok(error_response(required_field_error("query")))

    session = get_education_session()
    try:
        search_pattern = f"%{query}%"
        stmt = (
            select(Section)
            .where(
                or_(
                    Section.title.ilike(search_pattern),
                    Section.content_raw.ilike(search_pattern),
                    Section.big_idea.ilike(search_pattern),
                    Section.summary.ilike(search_pattern),
                )
            )
            .order_by(Section.section_code)
            .limit(limit)
        )

        sections = session.execute(stmt).scalars().all()

        if not sections:
            output_lines = [
                f"No sections found matching: '{query}'",
                "",
                "Try:",
                "- Different keywords",
                "- More general terms",
                "- Check spelling",
            ]
            return Ok([TextContent(type="text", text="\n".join(output_lines))])

        output_lines = [
            f"# Search Results for '{query}'",
            f"**Found**: {len(sections)} sections",
            "",
        ]

        for section in sections:
            snippet = ""
            content_lower = section.content_raw.lower()
            query_lower = query.lower()
            idx = content_lower.find(query_lower)
            if idx >= 0:
                start = max(0, idx - 50)
                end = min(len(section.content_raw), idx + len(query) + 50)
                snippet = "..." + section.content_raw[start:end].replace("\n", " ") + "..."

            output_lines.append(f"### {section.section_code}: {section.title}")
            output_lines.append(f"Type: {section.file_type}")
            if snippet:
                output_lines.append(f"Match: {snippet}")
            output_lines.append("")

        result = {
            "query": query,
            "count": len(sections),
            "results": [
                {
                    "section_code": s.section_code,
                    "title": s.title,
                    "file_type": s.file_type,
                    "duration_minutes": s.duration_minutes,
                }
                for s in sections
            ],
        }

        return Ok([
            TextContent(type="text", text="\n".join(output_lines)),
            TextContent(type="text", text=f"\n```json\n{json.dumps(result, indent=2, default=str)}\n```"),
        ])

    except Exception as e:
        return Err(f"Database error searching sections: {e}")
    finally:
        session.close()


async def handle_education_search_sections(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle education_search_sections tool call.

    Full-text search over section content.

    Args:
        arguments: Tool arguments containing:
            - query: Search query string
            - limit: Maximum results (default: 10)

    Returns:
        List of TextContent with matching sections
    """
    result = _search_sections_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _generate_atoms_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for generating atoms, returning a Result.

    Args:
        arguments: Tool arguments containing section_code and optional atom_types.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from backend.education.db import Section

    section_code = arguments.get("section_code")
    requested_types = arguments.get("atom_types", list(ATOM_TYPES.keys()))

    if not section_code:
        return Ok(error_response(required_field_error("section_code")))

    invalid_types = [t for t in requested_types if t not in ATOM_TYPES]
    if invalid_types:
        return Ok(
            error_response(invalid_value_error("atom_types", invalid_types, ["A", "B", "C", "D", "E", "F", "G"]))
        )

    session = get_education_session()
    try:
        stmt = select(Section).where(Section.section_code == section_code)
        section = session.execute(stmt).scalar_one_or_none()

        if not section:
            return Ok(
                error_response(
                    not_found_error("section", section_code, suggestions=["Use education_list_lessons first"])
                )
            )

        atoms = []
        for atom_type in requested_types:
            atom_def = ATOM_TYPES[atom_type]
            atom_spec = {
                "atom_type": atom_type,
                "content_type": atom_def["type"],
                "platform": atom_def["platform"],
                "duration_seconds": atom_def["duration_seconds"],
                "section_code": section_code,
                "section_title": section.title,
                "source_content": {
                    "big_idea": section.big_idea,
                    "summary": section.summary,
                    "physics_anchor": section.physics_anchor,
                    "lexicon": section.lexicon,
                },
                "script_prompt": _generate_script_prompt(atom_type, section),
                "visual_prompt": _generate_visual_prompt(atom_type, section),
            }
            atoms.append(atom_spec)

        output_lines = [
            f"# Generated Atoms for {section_code}",
            f"**Section**: {section.title}",
            f"**Atom Types**: {', '.join(requested_types)}",
            "",
        ]

        for atom in atoms:
            output_lines.append(f"## Atom {atom['atom_type']}: {atom['content_type']}")
            output_lines.append(f"- Platform: {atom['platform']}")
            output_lines.append(f"- Duration: {atom['duration_seconds']}s")
            output_lines.append("")

        result = {
            "section_code": section_code,
            "atom_count": len(atoms),
            "atoms": atoms,
        }

        return Ok([
            TextContent(type="text", text="\n".join(output_lines)),
            TextContent(type="text", text=f"\n```json\n{json.dumps(result, indent=2, default=str)}\n```"),
        ])

    except Exception as e:
        return Err(f"Database error generating atoms: {e}")
    finally:
        session.close()


async def handle_education_generate_atoms(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle education_generate_atoms tool call.

    Generates AtomSpec A-G content specifications from a section.

    Args:
        arguments: Tool arguments containing:
            - section_code: Section code to generate atoms for
            - atom_types: (optional) List of atom types to generate (default: all A-G)

    Returns:
        List of TextContent with generated atom specifications
    """
    result = _generate_atoms_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _bridge_to_content_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for bridging to content factory, returning a Result.

    Args:
        arguments: Tool arguments containing section_code and optional atom_types.

    Returns:
        Ok with list of TextContent on success, Err with error string on failure.
    """
    from backend.education.db import Section

    section_code = arguments.get("section_code")
    requested_types = arguments.get("atom_types", list(ATOM_TYPES.keys()))

    if not section_code:
        return Ok(error_response(required_field_error("section_code")))

    invalid_types = [t for t in requested_types if t not in ATOM_TYPES]
    if invalid_types:
        return Ok(
            error_response(invalid_value_error("atom_types", invalid_types, ["A", "B", "C", "D", "E", "F", "G"]))
        )

    session = get_education_session()
    try:
        stmt = select(Section).where(Section.section_code == section_code)
        section = session.execute(stmt).scalar_one_or_none()

        if not section:
            return Ok(
                error_response(
                    not_found_error("section", section_code, suggestions=["Use education_list_lessons first"])
                )
            )

        from ..content.handlers import handle_create_content_item

        created_items: list[dict[str, Any]] = []
        errors: list[dict[str, str]] = []

        for atom_type in requested_types:
            atom_def = ATOM_TYPES[atom_type]

            content_args = {
                "source_path": f"education://{section_code}",
                "source_type": "triangles",
                "title": f"{section.title} - {atom_def['type'].replace('_', ' ').title()}",
                "metadata": {
                    "atom_type": atom_type,
                    "content_type": atom_def["type"],
                    "platform": atom_def["platform"],
                    "duration_seconds": atom_def["duration_seconds"],
                    "section_code": section_code,
                    "big_idea": section.big_idea,
                    "physics_anchor": section.physics_anchor,
                },
            }

            try:
                cf_result = await handle_create_content_item(content_args)
                if cf_result and len(cf_result) > 0:
                    created_items.append(
                        {
                            "atom_type": atom_type,
                            "content_type": atom_def["type"],
                            "status": "created",
                            "result": cf_result[0].text if hasattr(cf_result[0], "text") else str(cf_result[0]),
                        }
                    )
            except Exception as e:
                errors.append(
                    {
                        "atom_type": atom_type,
                        "error": str(e),
                    }
                )

        output_lines = [
            f"# Content Bridge Results for {section_code}",
            f"**Section**: {section.title}",
            f"**Created**: {len(created_items)} items",
            f"**Errors**: {len(errors)}",
            "",
        ]

        if created_items:
            output_lines.append("## Created Items")
            for item in created_items:
                output_lines.append(f"- Atom {item['atom_type']} ({item['content_type']}): {item['status']}")
            output_lines.append("")

        if errors:
            output_lines.append("## Errors")
            for err in errors:
                output_lines.append(f"- Atom {err['atom_type']}: {err['error']}")
            output_lines.append("")

        summary = {
            "section_code": section_code,
            "created_count": len(created_items),
            "error_count": len(errors),
            "items": created_items,
            "errors": errors,
        }

        return Ok([
            TextContent(type="text", text="\n".join(output_lines)),
            TextContent(type="text", text=f"\n```json\n{json.dumps(summary, indent=2, default=str)}\n```"),
        ])

    except Exception as e:
        return Err(f"Database error bridging to content: {e}")
    finally:
        session.close()


async def handle_education_bridge_to_content(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle education_bridge_to_content tool call.

    Creates content items in Content Factory from education section atoms.

    Args:
        arguments: Tool arguments containing:
            - section_code: Section code to bridge
            - atom_types: (optional) List of atom types to create (default: all A-G)

    Returns:
        List of TextContent with created content item IDs
    """
    result = await _bridge_to_content_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


def _generate_script_prompt(atom_type: str, section: Any) -> str:
    """Generate a script prompt for the given atom type.

    Args:
        atom_type: Atom type letter (A-G)
        section: Section ORM object

    Returns:
        Script generation prompt string
    """
    atom_def = ATOM_TYPES[atom_type]
    duration = atom_def["duration_seconds"]

    prompts = {
        "A": f"Write a {duration}-second hook that grabs attention about: {section.big_idea or section.title}",
        "B": f"Create a {duration}-second visual proof script demonstrating: {section.physics_anchor or section.title}",
        "C": f"Write a {duration}-second mind-blowing reveal about: {section.big_idea or section.title}",
        "D": f"Create a {duration}-second story narrative explaining: {section.summary or section.title}",
        "E": f"Design a {duration}-second challenge/quiz about: {section.title}",
        "F": f"Write a {duration}-second detailed explainer covering: {section.summary or section.title}",
        "G": f"Create a Twitter thread breaking down: {section.big_idea or section.title}",
    }

    return prompts.get(atom_type, f"Generate content for {section.title}")


def _generate_visual_prompt(atom_type: str, section: Any) -> str:
    """Generate a visual/Manim prompt for the given atom type.

    Args:
        atom_type: Atom type letter (A-G)
        section: Section ORM object

    Returns:
        Visual generation prompt string
    """
    prompts = {
        "A": f"Create eye-catching animation for hook: {section.title}",
        "B": f"Animate mathematical proof: {section.physics_anchor or section.title}",
        "C": f"Create dramatic reveal animation: {section.big_idea or section.title}",
        "D": f"Create storytelling visuals: {section.title}",
        "E": f"Design interactive challenge graphics: {section.title}",
        "F": f"Create detailed explanatory diagrams: {section.title}",
        "G": f"Design thread-friendly graphics: {section.title}",
    }

    return prompts.get(atom_type, f"Generate visuals for {section.title}")
