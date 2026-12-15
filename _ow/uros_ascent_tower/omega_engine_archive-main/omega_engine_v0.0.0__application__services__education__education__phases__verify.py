"""
--- yaml
title: verify
file_name: verify.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/phases/verify.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

VERIFY phase -- Cartographer agent integration.

Prepares input for the Cartographer agent and parses its congruence
verification output.  Produces ``05_verified.json``.

Congruence formula:
    congruence = 1 - (|log_claims - physical_evidence| / max(log_claims, 1))

Pass gate: congruence >= 0.8
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from backend.logging_config import get_logger

log = get_logger(__name__)

CONGRUENCE_THRESHOLD = 0.8


def prepare_input(
    validated_path: Path,
    validated_data: dict[str, Any],
    lesson_code: str,
) -> dict[str, Any]:
    """Build the prompt payload sent to the Cartographer agent.

    Args:
        validated_path: Path to ``04_validated.json``.
        validated_data: Parsed content of ``04_validated.json``.
        lesson_code: Lesson identifier.

    Returns:
        Dict suitable for agent invocation.
    """
    return {
        "phase": "verify",
        "lesson_code": lesson_code,
        "input_file": str(validated_path),
        "validation_results": validated_data.get("validation_results", {}),
    }


def compute_congruence(log_claims: int, physical_evidence: int) -> float:
    """Calculate congruence score.

    Args:
        log_claims: Number of verifiable claims made.
        physical_evidence: Number of claims with verified evidence.

    Returns:
        Congruence score in [0, 1].
    """
    denominator = max(log_claims, 1)
    return round(1 - (abs(log_claims - physical_evidence) / denominator), 4)


def check_pass(congruence_score: float) -> bool:
    """Determine whether the verification passes the quality gate.

    Args:
        congruence_score: Computed congruence score.

    Returns:
        ``True`` if congruence >= threshold (0.8).
    """
    return congruence_score >= CONGRUENCE_THRESHOLD


def parse_output(raw: dict[str, Any]) -> dict[str, Any]:
    """Parse and normalise raw Cartographer agent output.

    Ensures the output conforms to the ``05_verified.json`` schema.
    Recomputes gate_result from congruence_score if missing.

    Args:
        raw: Raw JSON returned by the Cartographer agent.

    Returns:
        Normalised verification output dict.

    Raises:
        ValueError: If required fields are missing.
    """
    congruence_score = raw.get("congruence_score")
    if congruence_score is None:
        raise ValueError("Agent output missing 'congruence_score'")

    congruence_score = float(congruence_score)
    claims_verified = raw.get("claims_verified", [])

    # Always recompute gate_result from congruence_score
    passed = check_pass(congruence_score)
    verdict = raw.get("verdict", "PASS" if passed else "FAIL")
    gate_result = "pass" if passed else "fail"

    return {
        "phase": "verify",
        "lesson_code": raw.get("lesson_code", ""),
        "status": "complete",
        "verification": {
            "lesson_title": raw.get("lesson_title", ""),
            "congruence_score": congruence_score,
            "verdict": verdict,
            "claims_verified": claims_verified,
            "semiotic_drift": raw.get("semiotic_drift", []),
            "topological_anomalies": raw.get("topological_anomalies", []),
            "recommendations": raw.get("recommendations", []),
            "gate_result": gate_result,
        },
    }


def write_output(output_dir: Path, data: dict[str, Any]) -> Path:
    """Write ``05_verified.json`` to *output_dir*.

    Returns:
        Path to the written file.
    """
    import json

    path = output_dir / "05_verified.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        json.dump(data, f, indent=2)
    log.info("Wrote verified output", path=str(path))
    return path
