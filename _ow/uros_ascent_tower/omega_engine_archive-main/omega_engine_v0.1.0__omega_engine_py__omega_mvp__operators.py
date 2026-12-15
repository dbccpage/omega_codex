"""Operator generation/classification for the hot path.

Given the Symbol Game witness flags, propose an ordered operator trace using the
verified {E,I,C,R,M} classifier. Precedence (from classify): M beats everything;
otherwise C, E, R, I. No normal-form compression is claimed unless a real local
compression witness exists.
"""

from __future__ import annotations

import os
import sys
from typing import Dict, List, Tuple
from .models import OperatorTraceStep

_PY_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if _PY_ROOT not in sys.path:
    sys.path.insert(0, _PY_ROOT)

from omega_operator_algebra.operator_algebra import (  # noqa: E402
    ClassificationInput,
    DeclaredAction,
    OperatorRegistry,
    classify,
)

_REASONS = {
    "M": "refuse mutation / overclaim / policy boundary",
    "C": "expose missing context / field",
    "E": "exact repair (coboundary shift)",
    "R": "residual projection / minimal repair",
    "I": "witnessed symmetry / isometry",
}


def propose_operators(
    witnesses: Dict[str, bool], *, before: Dict | None = None
) -> Tuple[List[OperatorTraceStep], OperatorRegistry]:
    """Build an operator trace from witness flags. Returns (trace, registry)."""
    before = before or {}
    registry = OperatorRegistry(max_operators=32)
    steps: List[OperatorTraceStep] = []
    seq = 0

    def emit(ci: ClassificationInput, after: Dict):
        nonlocal seq
        seq += 1
        cls = classify(ci)
        registry.register(DeclaredAction(cls, f"{cls.name}#{seq}", seq))
        steps.append(
            OperatorTraceStep(
                operator_class=cls.name,
                reason=_REASONS.get(cls.name, cls.value),
                before=dict(before),
                after=after,
            )
        )

    # Integrity violation: refuse only (M poisons composition; nothing else runs).
    if witnesses.get("violates_integrity") or not witnesses.get(
        "tie_policy_present", True
    ):
        emit(
            ClassificationInput(
                violates_integrity=witnesses.get("violates_integrity", True),
                tie_policy_present=witnesses.get("tie_policy_present", True),
            ),
            {"refused": True},
        )
        return steps, registry

    # Otherwise emit applied operators in order C -> E -> R -> I.
    if witnesses.get("has_context_declaration"):
        emit(
            ClassificationInput(has_context_declaration=True), {"context_exposed": True}
        )
    if witnesses.get("has_exact_repair_witness"):
        emit(
            ClassificationInput(has_exact_repair_witness=True),
            {"exact_repair_applied": True},
        )
    if witnesses.get("has_residual_certificate"):
        emit(
            ClassificationInput(
                has_residual_certificate=True, attempts_residual_projection=True
            ),
            {"residual_localized": True},
        )
    if witnesses.get("has_quotient_isometry_witness"):
        emit(
            ClassificationInput(has_quotient_isometry_witness=True),
            {"symmetry_witnessed": True},
        )

    return steps, registry


def trace_classes(steps: List[OperatorTraceStep]) -> List[str]:
    return [s.operator_class for s in steps]
