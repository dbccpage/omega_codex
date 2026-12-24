"""
--- yaml
title: lesson_pipeline
file_name: lesson_pipeline.py
file_location: ~/anomalon/anomalon_kernel/engines/education/
status: Crystallized
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
lambda_id: LAMBDA-EDU-ENGINE-001
---
"""

from __future__ import annotations

from typing import Any

from anomalon_kernel.domain import Err, Ok, Result
from anomalon_kernel.domain.education.models import LessonAtom, PedagogicalMode


def validate_lesson_structure(lesson_data: dict[str, Any]) -> Result[LessonAtom, str]:
    """Validate that a lesson conforms to the required structure (Omega Gate).

    Enforces the Subobject Classifier:
    - Must be a dictionary.
    - Must have 'atom_type' mapping to one of the 7 Pedagogical Modes (A-G).
    - Returns typed Result[LessonAtom, Err].
    """
    if not isinstance(lesson_data, dict):
        return Err("lesson_data must be a dict")

    # Title check
    title = lesson_data.get("title")
    if not title or not isinstance(title, str):
        return Err("lesson_data missing required field: title")

    # ID check
    atom_id = lesson_data.get("atom_id")
    if not atom_id or not isinstance(atom_id, str):
        return Err("lesson_data missing required field: atom_id")

    # Mode check (The 7 Modes)
    raw_mode = lesson_data.get("atom_type")
    try:
        # Strict typed instantiation
        mode = PedagogicalMode(raw_mode)
    except ValueError:
        return Err(f"Invalid Pedagogical Mode: {raw_mode}. Must be one of A-G (concept, example, etc.)")

    # Graph Construction (Inflation)
    atom = LessonAtom(atom_id=atom_id, atom_type=mode, title=title)

    return Ok(atom)
