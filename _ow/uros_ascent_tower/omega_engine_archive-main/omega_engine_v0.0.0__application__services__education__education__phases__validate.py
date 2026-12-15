"""
--- yaml
title: validate
file_name: validate.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/phases/validate.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

VALIDATE phase -- Pedagogy agent integration.

Prepares input for the Pedagogy agent and parses its 5-dimension
rubric validation output.  Produces ``04_validated.json``.

Dimension weights:
    Clarity      0.30
    Accuracy     0.25
    Prerequisites 0.20
    Engagement   0.15
    Atomicity    0.10

Pass gate: overall >= 3.0 AND every dimension >= 2.0
"""

from __future__ import annotations

from pathlib import Path
from typing import Any, Optional

from backend.logging_config import get_logger

log = get_logger(__name__)

DIMENSION_WEIGHTS: dict[str, float] = {
    "clarity": 0.30,
    "accuracy": 0.25,
    "prerequisites": 0.20,
    "engagement": 0.15,
    "atomicity": 0.10,
}

REQUIRED_DIMENSIONS = frozenset(DIMENSION_WEIGHTS.keys())

PASS_THRESHOLD = 3.0
DIMENSION_FLOOR = 2.0
EXCELLENCE_THRESHOLD = 4.0
EXCELLENCE_DIMENSION_FLOOR = 3.0


def prepare_input(
    compressed_path: Path,
    compressed_data: dict[str, Any],
    lesson_code: str,
) -> dict[str, Any]:
    """Build the prompt payload sent to the Pedagogy agent.

    Args:
        compressed_path: Path to ``03_compressed.json``.
        compressed_data: Parsed content of ``03_compressed.json``.
        lesson_code: Lesson identifier (e.g. ``"003"``).

    Returns:
        Dict suitable for agent invocation.
    """
    return {
        "phase": "validate",
        "lesson_code": lesson_code,
        "input_file": str(compressed_path),
        "compressed_sections": compressed_data.get("compressed_sections", []),
    }


def compute_overall_score(dimensions: dict[str, float]) -> float:
    """Compute the weighted overall score from dimension scores.

    Args:
        dimensions: Mapping of dimension name to score (1-5).

    Returns:
        Weighted average score.

    Raises:
        ValueError: If a required dimension is missing.
    """
    missing = REQUIRED_DIMENSIONS - set(dimensions.keys())
    if missing:
        raise ValueError(f"Missing required dimensions: {sorted(missing)}")

    total = sum(dimensions[dim] * weight for dim, weight in DIMENSION_WEIGHTS.items())
    return round(total, 4)


def check_pass(dimensions: dict[str, float], overall: Optional[float] = None) -> bool:
    """Determine whether the validation passes the quality gate.

    Pass criteria: ``overall >= 3.0`` **and** every dimension ``>= 2.0``.

    Args:
        dimensions: Mapping of dimension name to score.
        overall: Pre-computed overall score; computed if *None*.

    Returns:
        ``True`` if the content passes.
    """
    if set(dimensions.keys()) < REQUIRED_DIMENSIONS:
        return False

    if overall is None:
        overall = compute_overall_score(dimensions)

    if overall < PASS_THRESHOLD:
        return False

    return all(score >= DIMENSION_FLOOR for score in dimensions.values())


def parse_output(raw: dict[str, Any]) -> dict[str, Any]:
    """Parse and normalise raw Pedagogy agent output.

    Ensures the output conforms to the ``04_validated.json`` schema.
    If the agent omits ``passed``, it is recomputed from dimension scores.

    Args:
        raw: Raw JSON returned by the Pedagogy agent.

    Returns:
        Normalised validation output dict.

    Raises:
        ValueError: If required fields are missing.
    """
    validation = raw.get("validation_results") or raw
    dimensions = validation.get("dimensions")
    if not dimensions:
        raise ValueError("Agent output missing 'dimensions' in validation_results")

    missing = REQUIRED_DIMENSIONS - set(dimensions.keys())
    if missing:
        raise ValueError(f"Agent output missing dimensions: {sorted(missing)}")

    overall = compute_overall_score(dimensions)
    passed = check_pass(dimensions, overall)

    return {
        "phase": "validate",
        "lesson_code": raw.get("lesson_code", ""),
        "status": "complete",
        "validation_results": {
            "overall_score": overall,
            "dimensions": {d: float(dimensions[d]) for d in REQUIRED_DIMENSIONS},
            "passed": passed,
            "issues": validation.get("issues", []),
            "section_scores": validation.get("section_scores", []),
        },
    }


def write_output(output_dir: Path, data: dict[str, Any]) -> Path:
    """Write ``04_validated.json`` to *output_dir*.

    Returns:
        Path to the written file.
    """
    import json

    path = output_dir / "04_validated.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        json.dump(data, f, indent=2)
    log.info("Wrote validated output", path=str(path))
    return path
