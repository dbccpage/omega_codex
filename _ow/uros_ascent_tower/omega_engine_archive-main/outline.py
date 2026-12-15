"""
--- yaml
title: outline
file_name: outline.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/phases/outline.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

OUTLINE phase -- Lesson Planner agent integration.

Prepares input for the Lesson Planner agent and validates its structured
lesson outline output.  Produces ``01_outline.json``.

Required output keys: lesson_title, learning_objectives[], sections[].
Each section: section_title/title, duration_minutes, learning_objectives, hook_angle.
Learning objectives must include Bloom's taxonomy level.

L1-002: Sprint 114.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from backend.logging_config import get_logger

log = get_logger(__name__)

VALID_BLOOMS_LEVELS = frozenset({"remember", "understand", "apply", "analyze", "evaluate", "create"})

REQUIRED_SECTION_KEYS = frozenset({"title", "duration_minutes", "learning_objectives", "hook_angle"})


def prepare_input(
    topic: str,
    prerequisites: list[str],
    course_context: str = "",
    target_audience: str = "",
    style_guide: str = "",
    lesson_code: str = "",
) -> dict[str, Any]:
    """Build the prompt payload sent to the Lesson Planner agent.

    Args:
        topic: The lesson topic.
        prerequisites: Concepts already introduced in prior lessons.
        course_context: Where the lesson sits in the course structure.
        target_audience: Audience specification.
        style_guide: Reference to the course style guide.
        lesson_code: Lesson identifier.

    Returns:
        Dict suitable for agent invocation.
    """
    return {
        "phase": "outline",
        "lesson_code": lesson_code,
        "topic": topic,
        "prerequisites": prerequisites,
        "course_context": course_context,
        "target_audience": target_audience,
        "style_guide": style_guide,
    }


def validate_output(raw: dict[str, Any]) -> list[str]:
    """Validate that agent output contains required keys and structure.

    Args:
        raw: Raw JSON returned by the Lesson Planner agent.

    Returns:
        List of validation errors (empty if valid).
    """
    errors: list[str] = []

    if "lesson_title" not in raw:
        errors.append("Missing required key: 'lesson_title'")

    objectives = raw.get("learning_objectives")
    if not objectives:
        errors.append("Missing or empty: 'learning_objectives'")
    elif isinstance(objectives, list):
        for i, obj in enumerate(objectives):
            if not isinstance(obj, dict):
                errors.append(f"learning_objectives[{i}] is not a dict")
                continue
            blooms = obj.get("blooms_level", "")
            if blooms and blooms.lower() not in VALID_BLOOMS_LEVELS:
                errors.append(f"learning_objectives[{i}] has invalid blooms_level: '{blooms}'")

    sections = raw.get("sections")
    if not sections:
        errors.append("Missing or empty: 'sections'")
    elif isinstance(sections, list):
        for i, section in enumerate(sections):
            if not isinstance(section, dict):
                errors.append(f"sections[{i}] is not a dict")
                continue
            # Accept both 'title' and 'section_title'
            has_title = "title" in section or "section_title" in section
            if not has_title:
                errors.append(f"sections[{i}] missing 'title' or 'section_title'")
            for key in ("duration_minutes", "learning_objectives", "hook_angle"):
                if key not in section:
                    errors.append(f"sections[{i}] missing '{key}'")

    return errors


def parse_output(raw: dict[str, Any]) -> dict[str, Any]:
    """Parse and normalise raw Lesson Planner agent output.

    Ensures the output conforms to the ``01_outline.json`` schema.

    Args:
        raw: Raw JSON returned by the Lesson Planner agent.

    Returns:
        Normalised outline output dict.

    Raises:
        ValueError: If required fields are missing.
    """
    errors = validate_output(raw)
    if errors:
        raise ValueError(f"Invalid outline output: {'; '.join(errors)}")

    sections = []
    for section in raw.get("sections", []):
        title = section.get("title") or section.get("section_title", "")
        sections.append(
            {
                "id": section.get("id", ""),
                "title": title,
                "duration_minutes": section.get("duration_minutes", 0),
                "blooms_level": section.get("blooms_level", ""),
                "learning_objectives": section.get("learning_objectives", []),
                "core_concept": section.get("core_concept", ""),
                "hook_angle": section.get("hook_angle", ""),
                "visual_proof_needed": section.get("visual_proof_needed", False),
                "exercises": section.get("exercises", []),
            }
        )

    return {
        "phase": "outline",
        "lesson_code": raw.get("lesson_code", ""),
        "status": "complete",
        "lesson_title": raw["lesson_title"],
        "lesson_summary": raw.get("lesson_summary", ""),
        "estimated_duration_minutes": raw.get("estimated_duration_minutes", 0),
        "learning_objectives": raw.get("learning_objectives", []),
        "prerequisites_used": raw.get("prerequisites_used", []),
        "new_concepts_introduced": raw.get("new_concepts_introduced", []),
        "sections": sections,
    }


def write_output(output_dir: Path, data: dict[str, Any]) -> Path:
    """Write ``01_outline.json`` to *output_dir*.

    Returns:
        Path to the written file.
    """
    path = output_dir / "01_outline.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        json.dump(data, f, indent=2)
    log.info("Wrote outline output", path=str(path))
    return path
