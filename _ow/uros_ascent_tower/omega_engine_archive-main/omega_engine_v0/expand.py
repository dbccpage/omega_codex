"""
--- yaml
title: expand
file_name: expand.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/phases/expand.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

EXPAND phase -- Monkey agent integration.

Prepares input for the Monkey agent and validates its expansive first-draft
output.  Produces ``02_expanded.json``.

Monkey confidence levels are categorical (high|medium|low) per monkey.md schema.
Mapped to numeric for downstream Cartographer use:
    high   = 0.8
    medium = 0.5
    low    = 0.2

L1-003: Sprint 114.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from backend.logging_config import get_logger

log = get_logger(__name__)

CONFIDENCE_MAP: dict[str, float] = {
    "high": 0.8,
    "medium": 0.5,
    "low": 0.2,
}


def prepare_input(
    outline_path: Path,
    outline_data: dict[str, Any],
    lesson_code: str = "",
) -> dict[str, Any]:
    """Build the prompt payload sent to the Monkey agent.

    Args:
        outline_path: Path to ``01_outline.json``.
        outline_data: Parsed content of ``01_outline.json``.
        lesson_code: Lesson identifier.

    Returns:
        Dict suitable for agent invocation.
    """
    return {
        "phase": "expand",
        "lesson_code": lesson_code,
        "input_file": str(outline_path),
        "outline": outline_data,
        "sections": outline_data.get("sections", []),
        "learning_objectives": outline_data.get("learning_objectives", []),
    }


def map_confidence(confidence: str) -> float:
    """Map categorical confidence to numeric value.

    Args:
        confidence: One of 'high', 'medium', 'low'.

    Returns:
        Numeric confidence value.
    """
    return CONFIDENCE_MAP.get(confidence.lower(), 0.5)


def validate_output(
    raw: dict[str, Any],
    outline_sections: list[dict[str, Any]] | None = None,
) -> list[str]:
    """Validate that agent output has required structure and coverage.

    Args:
        raw: Raw JSON returned by the Monkey agent.
        outline_sections: Sections from the outline to check coverage.

    Returns:
        List of validation errors (empty if valid).
    """
    errors: list[str] = []

    expanded = raw.get("expanded_sections")
    if not expanded:
        errors.append("Missing or empty: 'expanded_sections'")
        return errors

    if not isinstance(expanded, list):
        errors.append("'expanded_sections' is not a list")
        return errors

    for i, section in enumerate(expanded):
        if not isinstance(section, dict):
            errors.append(f"expanded_sections[{i}] is not a dict")
            continue
        if "content_draft" not in section and "content" not in section:
            errors.append(f"expanded_sections[{i}] missing 'content_draft' or 'content'")

    # Check coverage: every outline section should appear
    if outline_sections:
        outline_ids = {
            s.get("id") or s.get("section_id", "") for s in outline_sections if s.get("id") or s.get("section_id")
        }
        expanded_ids = {s.get("section_id") or s.get("id", "") for s in expanded if s.get("section_id") or s.get("id")}
        missing = outline_ids - expanded_ids
        if missing:
            errors.append(f"Missing sections from outline: {sorted(missing)}")

    return errors


def parse_output(raw: dict[str, Any]) -> dict[str, Any]:
    """Parse and normalise raw Monkey agent output.

    Ensures the output conforms to the ``02_expanded.json`` schema.
    Maps categorical confidence levels to numeric values.

    Args:
        raw: Raw JSON returned by the Monkey agent.

    Returns:
        Normalised expanded output dict.

    Raises:
        ValueError: If required fields are missing.
    """
    errors = validate_output(raw)
    if errors:
        raise ValueError(f"Invalid expand output: {'; '.join(errors)}")

    expanded_sections = []
    for section in raw.get("expanded_sections", []):
        claims = []
        for claim in section.get("claims", []):
            confidence_raw = claim.get("confidence", "medium")
            confidence_numeric = (
                confidence_raw if isinstance(confidence_raw, (int, float)) else map_confidence(str(confidence_raw))
            )
            claims.append(
                {
                    "claim": claim.get("claim", ""),
                    "confidence": confidence_raw,
                    "confidence_numeric": confidence_numeric,
                    "source_hint": claim.get("source_hint", ""),
                }
            )

        content = section.get("content_draft") or section.get("content", "")
        expanded_sections.append(
            {
                "section_id": section.get("section_id") or section.get("id", ""),
                "title": section.get("title", ""),
                "content_draft": content,
                "hooks": section.get("hooks", []),
                "analogies": section.get("analogies", []),
                "thought_experiments": section.get("thought_experiments", []),
                "visual_proof_suggestions": section.get("visual_proof_suggestions", []),
                "claims": claims,
                "exercises_draft": section.get("exercises_draft", []),
                "word_count": section.get("word_count", len(content.split())),
            }
        )

    total_word_count = sum(s["word_count"] for s in expanded_sections)

    return {
        "phase": "expand",
        "lesson_code": raw.get("lesson_code", ""),
        "status": "complete",
        "lesson_title": raw.get("lesson_title", ""),
        "expanded_sections": expanded_sections,
        "total_word_count": total_word_count,
        "coverage_score": raw.get("coverage_score", 1.0),
    }


def write_output(output_dir: Path, data: dict[str, Any]) -> Path:
    """Write ``02_expanded.json`` to *output_dir*.

    Returns:
        Path to the written file.
    """
    path = output_dir / "02_expanded.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        json.dump(data, f, indent=2)
    log.info("Wrote expanded output", path=str(path))
    return path
