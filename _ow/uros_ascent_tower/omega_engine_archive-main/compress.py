"""
--- yaml
title: compress
file_name: compress.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/phases/compress.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

COMPRESS phase -- Jester agent integration.

Prepares input for the Jester agent and validates its compressed/attacked
output.  Produces ``03_compressed.json``.

Compression metric: output total word count < input total word count.
Attack report: total_attacks, severity_breakdown, compression_ratio.

L1-004: Sprint 114.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from backend.logging_config import get_logger

log = get_logger(__name__)


def prepare_input(
    expanded_path: Path,
    expanded_data: dict[str, Any],
    lesson_code: str = "",
) -> dict[str, Any]:
    """Build the prompt payload sent to the Jester agent.

    Includes ``phase_context: education_pipeline_compress`` to distinguish
    the pipeline compression role from the organizational hubris detection role.

    Args:
        expanded_path: Path to ``02_expanded.json``.
        expanded_data: Parsed content of ``02_expanded.json``.
        lesson_code: Lesson identifier.

    Returns:
        Dict suitable for agent invocation.
    """
    sections = expanded_data.get("expanded_sections", [])
    claims = []
    for section in sections:
        for claim in section.get("claims", []):
            claims.append(claim)

    return {
        "phase": "compress",
        "phase_context": "education_pipeline_compress",
        "lesson_code": lesson_code,
        "input_file": str(expanded_path),
        "expanded_sections": sections,
        "claims": claims,
    }


def validate_output(
    raw: dict[str, Any],
    input_word_count: int | None = None,
) -> list[str]:
    """Validate that agent output has required structure and compression.

    Args:
        raw: Raw JSON returned by the Jester agent.
        input_word_count: Total word count of the expanded input for compression check.

    Returns:
        List of validation errors (empty if valid).
    """
    errors: list[str] = []

    compressed = raw.get("compressed_sections")
    if not compressed:
        errors.append("Missing or empty: 'compressed_sections'")
    elif isinstance(compressed, list):
        for i, section in enumerate(compressed):
            if not isinstance(section, dict):
                errors.append(f"compressed_sections[{i}] is not a dict")
                continue
            if "content" not in section:
                errors.append(f"compressed_sections[{i}] missing 'content'")

    attack_report = raw.get("attack_report")
    if not attack_report:
        errors.append("Missing: 'attack_report'")
    elif isinstance(attack_report, dict):
        for key in ("total_attacks", "severity_breakdown", "compression_ratio"):
            if key not in attack_report:
                errors.append(f"attack_report missing '{key}'")

    # Check compression: output should be smaller than input
    if input_word_count is not None and compressed and isinstance(compressed, list):
        output_word_count = sum(
            s.get("word_count", len(s.get("content", "").split())) for s in compressed if isinstance(s, dict)
        )
        if output_word_count >= input_word_count:
            errors.append(f"Compression failed: output ({output_word_count}) >= input ({input_word_count})")

    return errors


def parse_output(raw: dict[str, Any]) -> dict[str, Any]:
    """Parse and normalise raw Jester agent output.

    Ensures the output conforms to the ``03_compressed.json`` schema.

    Args:
        raw: Raw JSON returned by the Jester agent.

    Returns:
        Normalised compressed output dict.

    Raises:
        ValueError: If required fields are missing.
    """
    errors = validate_output(raw)
    if errors:
        raise ValueError(f"Invalid compress output: {'; '.join(errors)}")

    compressed_sections = []
    for section in raw.get("compressed_sections", []):
        content = section.get("content", "")
        compressed_sections.append(
            {
                "section_id": section.get("section_id") or section.get("id", ""),
                "title": section.get("title", ""),
                "content": content,
                "attacks": section.get("attacks", []),
                "word_count": section.get("word_count", len(content.split())),
            }
        )

    total_word_count = sum(s["word_count"] for s in compressed_sections)

    attack_report = raw.get("attack_report", {})

    return {
        "phase": "compress",
        "lesson_code": raw.get("lesson_code", ""),
        "status": "complete",
        "lesson_title": raw.get("lesson_title", ""),
        "compressed_sections": compressed_sections,
        "attack_report": {
            "total_attacks": attack_report.get("total_attacks", 0),
            "severity_breakdown": attack_report.get("severity_breakdown", {}),
            "compression_ratio": attack_report.get("compression_ratio", 0.0),
        },
        "total_word_count": total_word_count,
    }


def write_output(output_dir: Path, data: dict[str, Any]) -> Path:
    """Write ``03_compressed.json`` to *output_dir*.

    Returns:
        Path to the written file.
    """
    path = output_dir / "03_compressed.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        json.dump(data, f, indent=2)
    log.info("Wrote compressed output", path=str(path))
    return path
