"""
--- yaml
title: brier_calculator
file_name: brier_calculator.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Brier Score Calculator.

Pure functions for computing Brier scores in evaluation tracking.
Split from evaluation_handlers.py per STORY-032-008.

Functions:
- brier_binary: Basic binary Brier score (p - actual)^2
- compute_brier_scores_v62: Per-target Brier scores for v6.2 schema
"""


def brier_binary(p: float, actual: int) -> float:
    """Compute binary Brier score.

    Args:
        p: Predicted probability [0, 1]
        actual: Actual outcome (0 or 1)

    Returns:
        Brier score = (p - actual)^2
        Range: [0, 1] where 0 is perfect, 1 is worst
    """
    return (p - actual) ** 2


def compute_brier_scores_v62(targets: dict, predictions: dict, outcomes: dict) -> tuple[dict[str, float], float]:
    """Compute per-target Brier scores for v6.2 schema.

    Args:
        targets: Target definitions from BLOB1 {"target_name": {"type": "boolean", ...}}
        predictions: Predictions from BLOB1 {"target_name": {"p": 0.85}, ...}
        outcomes: Outcomes from BLOB2 {"target_name": {"value": true/false}, ...}

    Returns:
        Tuple of (per_target_scores, aggregate_score)
        per_target_scores: {"target_name": 0.0225, ...}
        aggregate_score: Mean of all target Brier scores
    """
    per_target_scores: dict[str, float] = {}

    for target_name, target_def in targets.items():
        # Get prediction for this target
        pred = predictions.get(target_name, {})
        p = pred.get("p") if isinstance(pred, dict) else None

        if p is None:
            # Skip targets without predictions
            continue

        # Get outcome for this target
        outcome = outcomes.get(target_name, {})
        value = outcome.get("value") if isinstance(outcome, dict) else None

        if value is None:
            # Skip targets without outcomes
            continue

        # Convert outcome to numeric for Brier calculation
        target_type = target_def.get("type", "boolean")
        if target_type == "boolean":
            actual = 1 if value else 0
        elif target_type == "numeric":
            # For numeric targets, use threshold comparison
            threshold = target_def.get("threshold", 0)
            actual = 1 if value >= threshold else 0
        else:
            # For categorical, assume first category is "success"
            categories = target_def.get("categories", [])
            actual = 1 if (categories and value == categories[0]) else 0

        # Compute Brier score: (p - actual)^2
        brier = brier_binary(float(p), actual)
        per_target_scores[target_name] = round(brier, 8)

    # Compute aggregate as mean of all target scores
    if per_target_scores:
        aggregate = sum(per_target_scores.values()) / len(per_target_scores)
    else:
        aggregate = 0.0

    return per_target_scores, round(aggregate, 8)
