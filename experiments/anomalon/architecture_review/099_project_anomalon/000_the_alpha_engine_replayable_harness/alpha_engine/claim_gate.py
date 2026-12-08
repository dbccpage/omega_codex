"""Finite claim schemas. Uncheckable cosmic claims are refused.

Independent of Paper 1's physics matrices; same refusal shape.
"""

from __future__ import annotations

from typing import Any


def _same(left: Any, right: Any) -> bool:
    """Equal with the same type at every depth: 1 is not True, [1] is not [True]."""
    if type(left) is not type(right):
        return False
    if type(left) is dict:
        return left.keys() == right.keys() and all(_same(left[k], right[k]) for k in left)
    if type(left) in (list, tuple):
        return len(left) == len(right) and all(_same(a, b) for a, b in zip(left, right))
    return bool(left == right)


def assess(request: Any) -> dict[str, str]:
    if type(request) is not dict:
        return {"status": "REFUSED", "reason": "Malformed request container."}
    kind = request.get("kind")
    if kind == "conjecture":
        return {
            "status": "CONJECTURE",
            "reason": "No certification requested or inferred.",
        }
    if kind == "all_reality_derived":
        return {
            "status": "REFUSED",
            "reason": "No checker for that claim schema.",
        }
    if kind == "replay_equality":
        if "replayed" not in request or "claimed" not in request:
            return {"status": "REFUSED", "reason": "Replay equality needs both encodings."}
        left = request["replayed"]
        right = request["claimed"]
        if not _same(left, right):
            return {"status": "REFUSED", "reason": "Replay differs from claimed regime."}
        return {
            "status": "CERTIFIED",
            "reason": "Equality of these two submitted regime encodings only.",
        }
    if kind == "integer_pair_equality":
        left, right = request.get("left"), request.get("right")
        if type(left) is not int or type(right) is not int:
            return {"status": "REFUSED", "reason": "Malformed integer payload."}
        if left != right:
            return {"status": "REFUSED", "reason": "Integers differ."}
        return {
            "status": "CERTIFIED",
            "reason": "Equality of these two submitted integers only.",
        }
    return {"status": "REFUSED", "reason": "No checker for this claim schema."}


def examples() -> dict[str, dict[str, str]]:
    requests = {
        "labelled_uncertainty": {"kind": "conjecture", "text": "A broader bridge may exist."},
        "true_finite_claim": {"kind": "integer_pair_equality", "left": 2, "right": 2},
        "false_promotion": {
            "kind": "integer_pair_equality",
            "left": 1,
            "right": 2,
            "claimed_status": "CERTIFIED",
        },
        "uncheckable_physical_claim": {
            "kind": "all_reality_derived",
            "claimed_status": "CERTIFIED",
        },
    }
    return {name: assess(value) for name, value in requests.items()}
