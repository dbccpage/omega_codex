"""
--- yaml
title: blob_converter
file_name: blob_converter.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
BLOB Format Converters.

Functions for converting between v6.1 and v6.2 BLOB schema formats.
Split from evaluation_handlers.py per STORY-032-008.

v6.1 format (legacy):
- predictions: {"p_success": 0.85, "estimated_duration_minutes": 30}
- actuals: {"actual": 1}

v6.2 format (current):
- targets: {"success_v1": {"type": "boolean", "statement": "...", "settlement_rule": "..."}}
- predictions: {"success_v1": {"p": 0.85}, "duration_minutes": {"p50": 30, "p90": 45}}
- outcomes: {"success_v1": {"value": true, "settled_by": "..."}}

Functions:
- extract_legacy_predictions: Convert v6.1 predictions to v6.2 format
- extract_legacy_outcomes: Convert v6.1 actuals to v6.2 outcomes format
"""


def extract_legacy_predictions(payload: dict) -> tuple[dict, dict]:
    """Convert v6.1 style predictions to v6.2 format for backwards compatibility.

    Args:
        payload: The full START payload

    Returns:
        Tuple of (targets, predictions) in v6.2 format
    """
    predictions_raw = payload.get("predictions", {})

    # Check if already v6.2 format (has targets field)
    if "targets" in payload and payload["targets"]:
        return payload["targets"], predictions_raw

    # Convert v6.1 format to v6.2
    p_success = predictions_raw.get("p_success", 0.5)
    estimated_duration = predictions_raw.get("estimated_duration_minutes")

    # Create default target
    targets = {
        "success_v1": {
            "type": "boolean",
            "statement": "Task completes successfully",
            "settlement_rule": "Manual assessment or CI pipeline",
        }
    }

    # Create v6.2 predictions format
    v62_predictions = {"success_v1": {"p": float(p_success)}}

    # Handle duration - convert integer to quantile format
    if estimated_duration:
        if isinstance(estimated_duration, dict):
            # Already in {p50, p90} format
            v62_predictions["duration_minutes"] = estimated_duration
        else:
            # Convert integer to quantile format
            duration_int = int(estimated_duration)
            v62_predictions["duration_minutes"] = {
                "p50": duration_int,
                "p90": int(duration_int * 1.5),  # Estimate p90 as 1.5x p50
            }

    # Copy confidence if present
    if "confidence" in predictions_raw:
        v62_predictions["success_v1"]["confidence"] = float(predictions_raw["confidence"])

    return targets, v62_predictions


def extract_legacy_outcomes(payload: dict, targets: dict) -> dict:
    """Convert v6.1 style actuals to v6.2 outcomes format for backwards compatibility.

    Args:
        payload: The full END payload
        targets: Target definitions from BLOB1 (unused but kept for API consistency)

    Returns:
        Outcomes dict in v6.2 format
    """
    # Check if already v6.2 format (has outcomes field)
    if "outcomes" in payload and payload["outcomes"]:
        return payload["outcomes"]

    # Convert v6.1 actuals to v6.2 outcomes
    actuals = payload.get("actuals", {})
    actual_value = actuals.get("actual")

    if actual_value is None:
        return {}

    # Create v6.2 outcomes format
    outcomes = {
        "success_v1": {
            "value": bool(int(actual_value)),
            "settled_by": "legacy_actuals_field",
        }
    }

    # Add duration if present
    if "actual_duration_minutes" in actuals:
        outcomes["duration_minutes"] = {
            "value": actuals["actual_duration_minutes"],
            "settled_by": "legacy_actuals_field",
        }

    return outcomes
