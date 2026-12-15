"""
--- yaml
title: meta6_supervisor
file_name: meta6_supervisor.py
file_location: anomalon_kernel/domain/rules/
status: Mature
invariance_level: Tier 16
logic_system: Trans-Abstraction Supervisor (Lambda META6-1..10)
substrate: Python
---

META6: TRANS-ABSTRACTION SUPERVISOR
===================================

Governance contract for field-of-fields, regime selection, and cross-field
coherence. Used by omega_py/sbe_audit.py SymmetryBreakingEngine.
Thresholds aligned with sbe_audit (symmetry >= 0.8, entropy <= 0.3).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence

import structlog
from functools import wraps

from anomalon_kernel.domain.rules.meta9_rules import Issue

__all__ = [
    "AbstractionField",
    "FieldCoherenceReport",
    "Meta6Supervisor",
    "RegimeSelection",
    "validate_compression_safety",
    "validate_field_coherence",
    "validate_regime_consistency",
]

# Thresholds from sbe_audit.py (RULE_M6_001)
SYMMETRY_THRESHOLD: float = 0.8
ENTROPY_THRESHOLD: float = 0.3


@dataclass(frozen=True)
class AbstractionField:
    """A single abstraction field with stability and entropy scores."""

    name: str
    stability_score: float
    entropy_score: float


@dataclass(frozen=True)
class RegimeSelection:
    """Selected regime (field) for the current problem, with fallback and rationale."""

    selected_field: str
    fallback_field: str
    rationale: str


@dataclass(frozen=True)
class FieldCoherenceReport:
    """Report on cross-field coherence and magic gaps."""

    is_coherent: bool
    cross_field_alignment: float
    magic_gaps: tuple[str, ...]


# ---------- RULE_M6_001: Cross-field coherence ----------


def validate_field_coherence(
    fields: Sequence[AbstractionField],
) -> List[Issue]:
    """RULE_M6_001: Cross-field coherence check.

    Flags when symmetry < SYMMETRY_THRESHOLD or entropy > ENTROPY_THRESHOLD.
    """
    issues: List[Issue] = []
    subject = "field_coherence"
    for f in fields:
        if f.stability_score < SYMMETRY_THRESHOLD:
            issues.append(
                Issue(
                    "RULE_M6_001",
                    (
                        f"Field '{f.name}' stability_score {f.stability_score} "
                        f"below threshold {SYMMETRY_THRESHOLD}"
                    ),
                    subject=subject,
                    severity="WARN",
                    details={"field": f.name, "stability_score": f.stability_score},
                )
            )
        if f.entropy_score > ENTROPY_THRESHOLD:
            issues.append(
                Issue(
                    "RULE_M6_001",
                    (
                        f"Field '{f.name}' entropy_score {f.entropy_score} "
                        f"above threshold {ENTROPY_THRESHOLD}"
                    ),
                    subject=subject,
                    severity="WARN",
                    details={"field": f.name, "entropy_score": f.entropy_score},
                )
            )
    return issues


# ---------- RULE_M6_002: Regime consistency ----------


def validate_regime_consistency(
    selection: RegimeSelection,
    fields: Sequence[AbstractionField],
) -> List[Issue]:
    """RULE_M6_002: Selected regime must exist in fields and be stable."""
    issues: List[Issue] = []
    names = {f.name for f in fields}
    if selection.selected_field not in names:
        issues.append(
            Issue(
                "RULE_M6_002",
                f"Selected field '{selection.selected_field}' not in available fields",
                subject="regime_selection",
                details={"available": list(names)},
            )
        )
    if selection.fallback_field and selection.fallback_field not in names:
        issues.append(
            Issue(
                "RULE_M6_002",
                f"Fallback field '{selection.fallback_field}' not in available fields",
                subject="regime_selection",
                severity="WARN",
            )
        )
    for f in fields:
        if f.name == selection.selected_field and f.stability_score < SYMMETRY_THRESHOLD:
            issues.append(
                Issue(
                    "RULE_M6_002",
                    f"Selected field '{f.name}' is not stable (score={f.stability_score})",
                    subject="regime_selection",
                )
            )
    return issues


# ---------- RULE_M6_003: Compression safety ----------


def validate_compression_safety(
    fields: Sequence[AbstractionField],
    *,
    min_fields_for_compression: int = 2,
) -> List[Issue]:
    """RULE_M6_003: Compressing N fields into 1 must not lose critical distinctions.

    When N >= min_fields_for_compression, at least one field must be stable
    to avoid compressing unstable state.
    """
    issues: List[Issue] = []
    if len(fields) < min_fields_for_compression:
        return issues
    stable_count = sum(1 for f in fields if f.stability_score >= SYMMETRY_THRESHOLD)
    if stable_count == 0:
        issues.append(
            Issue(
                "RULE_M6_003",
                "Cannot safely compress fields: no stable field to anchor compression",
                subject="compression",
                severity="WARN",
                details={"field_count": len(fields)},
            )
        )
    return issues


# ---------- Composite and orchestrator ----------


def validate_meta6(
    fields: Sequence[AbstractionField],
    selection: Optional[RegimeSelection] = None,
) -> List[Issue]:
    """Run all Meta6 rules. Optionally validate selection if provided."""
    issues: List[Issue] = []
    issues += validate_field_coherence(fields)
    issues += validate_compression_safety(fields)
    if selection is not None:
        issues += validate_regime_consistency(selection, fields)
    return issues


class Meta6Supervisor:
    """Trans-Abstraction Supervisor: selects regime from problem_spec and fields."""

    def select_regime(
        self,
        problem_spec: Dict[str, Any],
        fields: Sequence[AbstractionField],
        *,
        trace_id: str | None = None,
        step: int | None = None,
    ) -> RegimeSelection:
        """Return regime (selected field + fallback) for the given problem and fields.

        Chooses the field with highest stability_score that has entropy <= threshold.
        """
        if not fields:
            return RegimeSelection(
                selected_field="",
                fallback_field="",
                rationale="No fields available",
            )
        eligible = [
            f
            for f in fields
            if f.stability_score >= SYMMETRY_THRESHOLD
            and f.entropy_score <= ENTROPY_THRESHOLD
        ]
        if not eligible:
            best = max(fields, key=lambda f: f.stability_score)
            return RegimeSelection(
                selected_field=best.name,
                fallback_field="",
                rationale=f"No fully stable field; best effort: {best.name}",
            )
        primary = max(eligible, key=lambda f: f.stability_score)
        others = [f for f in eligible if f.name != primary.name]
        fallback = others[0].name if others else ""
        return RegimeSelection(
            selected_field=primary.name,
            fallback_field=fallback,
            rationale=f"Stable field selected (symmetry={primary.stability_score:.2f})",
        )


# ---------- Structlog wrapper ----------

_log_meta6 = structlog.get_logger()
_orig_select = Meta6Supervisor.select_regime


@wraps(_orig_select)
def _wrapped_select(
    self: Meta6Supervisor,
    problem_spec: Dict[str, Any],
    fields: Sequence[AbstractionField],
    *,
    trace_id: str | None = None,
    step: int | None = None,
) -> RegimeSelection:
    out = _orig_select(self, problem_spec, fields, trace_id=trace_id, step=step)
    _log_meta6.info(
        "meta6.regime",
        trace_id=trace_id,
        step=step,
        module=__name__,
        cls=self.__class__.__name__,
        method="select_regime",
        selected_field=out.selected_field,
        fallback_field=out.fallback_field,
    )
    return out


Meta6Supervisor.select_regime = _wrapped_select  # type: ignore[method-assign]
