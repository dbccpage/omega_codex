"""Finite witnessed-difference kernel inspired by ANA-004 Symbol Game proofs.

The checker tests the exact quotient question: does a requested readout factor
through the report map? A collision is a concrete obstruction, not a prose
judgment. No general theorem or model response is accepted by this function.
"""
from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True)
class Collision:
    left: str
    right: str
    report: str
    left_readout: str
    right_readout: str

@dataclass(frozen=True)
class FactorizationResult:
    factors: bool
    collision: Collision | None

def check_factorization(reports: dict[str, str], readouts: dict[str, str]) -> FactorizationResult:
    """Check finite fiber-constancy, equivalent to a decoder on realized reports."""
    reports, readouts = _table(reports), _table(readouts)
    if set(reports) != set(readouts):
        raise ValueError("report and readout maps must have the same input domain")
    inputs = list(reports)
    for i, left in enumerate(inputs):
        for right in inputs[i + 1:]:
            if reports[left] == reports[right] and readouts[left] != readouts[right]:
                return FactorizationResult(False, Collision(
                    left, right, reports[left], readouts[left], readouts[right]
                ))
    return FactorizationResult(True, None)

def run_two_rule_step(obstructed: bool | None, repair, construct):
    """Execute the explicit R1/R2 dispatch; unresolved decisions stay explicit."""
    if obstructed is True:
        return ("R1", repair())
    if obstructed is False:
        return ("R2", construct())
    return ("UNRESOLVED", None)


def _table(value: object) -> dict[str, str]:
    if not isinstance(value, dict) or not 1 <= len(value) <= 64 or not all(
        isinstance(key, str) and isinstance(item, str) for key, item in value.items()
    ):
        raise ValueError("expected a table of 1 to 64 named string values")
    return value


def parse_inscription(dialect: str, wire: str) -> str | None:
    """Return the G38 glyphs for one raw inscription. Angle balance belongs to a grammar."""
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ<>"
    if dialect not in ("g38", "legacy") or not isinstance(wire, str):
        raise ValueError("expected a named dialect and a string")
    allowed = alphabet if dialect == "g38" else alphabet.lower()
    if any(glyph not in allowed for glyph in wire):
        return None
    return wire.upper()


def check_rewrite(before: dict, after: dict, mapping: dict) -> dict:
    """Check one typed finite rewrite against its protected readout."""
    before, after, mapping = _table(before), _table(after), _table(mapping)
    if before.keys() != mapping.keys() or any(target not in after for target in mapping.values()):
        raise ValueError("rewrite must cover each source and map inside the declared target")
    failed = next((key for key in before if before[key] != after[mapping[key]]), None)
    return {"preserves": failed is None, "failed_input": failed}


def check_antibody(trigger: dict, control: dict) -> dict:
    """Check one failure signature and one nearby case it should spare."""
    required = {"before", "after", "mapping"}
    if any(not isinstance(case, dict) or set(case) != required for case in (trigger, control)):
        raise ValueError("each case must declare before, after, and mapping")
    if trigger["before"] != control["before"] or trigger["mapping"] != control["mapping"]:
        raise ValueError("trigger and control must share source readouts and the rewrite map")
    bad, good = check_rewrite(**trigger), check_rewrite(**control)
    failed = bad["failed_input"]
    return {"trigger": failed, "control_preserves": good["preserves"],
            "separates": failed is not None and good["preserves"]}


def check_composition(before: dict, middle: dict, after: dict, first: dict, second: dict) -> dict:
    """Check a pair of finite rewrites and their composite on one shared middle."""
    left = check_rewrite(before, middle, first)
    right = check_rewrite(middle, after, second)
    composite = {source: second[target] for source, target in first.items()}
    return {"first": left, "second": right, "composite": check_rewrite(before, after, composite)}
