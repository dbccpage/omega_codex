"""
--- yaml
title: meta8_cognitive
file_name: meta8_cognitive.py
file_location: anomalon_kernel/domain/rules/
status: Mature
invariance_level: Tier 8a
logic_system: Meta-Architecture and Cognitive (Lambdas 71-75 + Lambda_META)
substrate: Python
---

META8: META-ARCHITECTURE AND COGNITIVE
======================================

Governance for abstraction minimality, transfer coherence, and cognitive closure.
Derived from meta_abstraction codex (Lambda 72 minimal generators, closure, transfer).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, List, Optional, Sequence, Tuple

from anomalon_kernel.domain.rules.meta9_rules import Issue

__all__ = [
    "AbstractionDesign",
    "CognitiveRoute",
    "Meta8Cognitive",
    "TransferSpec",
    "TransferType",
    "validate_abstraction_minimality",
    "validate_cognitive_closure",
    "validate_transfer_coherence",
]


class TransferType(str, Enum):
    """Type of cross-domain transfer."""

    NEAR = "near"
    FAR = "far"
    ANALOGICAL = "analogical"


@dataclass(frozen=True)
class AbstractionDesign:
    """Design with generator count, minimality flag, and closure properties."""

    generator_count: int
    is_minimal: bool
    closure_properties: Tuple[str, ...]


@dataclass(frozen=True)
class TransferSpec:
    """Specification for transfer from source to target domain."""

    source_domain: str
    target_domain: str
    transfer_type: TransferType


@dataclass(frozen=True)
class CognitiveRoute:
    """Route through kernel path at given abstraction level with rationale."""

    kernel_path: Tuple[str, ...]
    abstraction_level: int
    rationale: str


# ---------- RULE_M8_001: Abstraction minimality ----------


def validate_abstraction_minimality(design: AbstractionDesign) -> List[Issue]:
    """RULE_M8_001: Generators must be minimal (no redundant concepts).

    When is_minimal is False but generator_count > 0, flag for review.
    """
    issues: List[Issue] = []
    if design.generator_count > 0 and not design.is_minimal:
        issues.append(
            Issue(
                "RULE_M8_001",
                (
                    f"Abstraction design has {design.generator_count} generators "
                    "but is_minimal=False; possible redundancy"
                ),
                subject="abstraction_design",
                severity="WARN",
                details={"generator_count": design.generator_count},
            )
        )
    return issues


# ---------- RULE_M8_002: Transfer coherence ----------


def validate_transfer_coherence(spec: TransferSpec) -> List[Issue]:
    """RULE_M8_002: Source and target domains must share structural mappings.

    Coherence: non-empty domains and consistent transfer type.
    """
    issues: List[Issue] = []
    if not (spec.source_domain or "").strip():
        issues.append(
            Issue(
                "RULE_M8_002",
                "TransferSpec source_domain must be non-empty",
                subject="transfer_spec",
            )
        )
    if not (spec.target_domain or "").strip():
        issues.append(
            Issue(
                "RULE_M8_002",
                "TransferSpec target_domain must be non-empty",
                subject="transfer_spec",
            )
        )
    if spec.source_domain == spec.target_domain and spec.transfer_type != TransferType.NEAR:
        issues.append(
            Issue(
                "RULE_M8_002",
                "Same source and target domain should use transfer_type NEAR",
                subject="transfer_spec",
                severity="WARN",
            )
        )
    return issues


# ---------- RULE_M8_003: Cognitive closure ----------


def validate_cognitive_closure(design: AbstractionDesign) -> List[Issue]:
    """RULE_M8_003: Abstraction operations must stay within their closure.

    If closure_properties is empty but generators exist, flag missing closure.
    """
    issues: List[Issue] = []
    if design.generator_count > 0 and not design.closure_properties:
        issues.append(
            Issue(
                "RULE_M8_003",
                "Abstraction design has generators but no closure_properties defined",
                subject="abstraction_design",
                severity="WARN",
            )
        )
    return issues


# ---------- Composite and orchestrator ----------


def validate_meta8(
    design: Optional[AbstractionDesign] = None,
    transfer_spec: Optional[TransferSpec] = None,
) -> List[Issue]:
    """Run all Meta8 rules for provided design and/or transfer spec."""
    issues: List[Issue] = []
    if design is not None:
        issues += validate_abstraction_minimality(design)
        issues += validate_cognitive_closure(design)
    if transfer_spec is not None:
        issues += validate_transfer_coherence(transfer_spec)
    return issues


class Meta8Cognitive:
    """Meta-Architecture and Cognitive: routes kernel path from problem_spec and abstraction level."""

    def route_kernel(
        self,
        problem_spec: Dict[str, Any],
        abstraction_level: int,
        *,
        trace_id: str | None = None,
        step: int | None = None,
    ) -> CognitiveRoute:
        """Return CognitiveRoute (kernel_path, abstraction_level, rationale).

        Default: single-step path and rationale derived from abstraction level.
        """
        domain = problem_spec.get("domain") or problem_spec.get("domain_tag") or "generic"
        kernel_id = problem_spec.get("kernel_id") or f"lambda_{domain}"
        path: Sequence[str] = (kernel_id,) if kernel_id else ()
        rationale = (
            f"Abstraction level {abstraction_level} for domain '{domain}'"
        )
        return CognitiveRoute(
            kernel_path=tuple(path),
            abstraction_level=abstraction_level,
            rationale=rationale,
        )


# ---------- Structlog wrapper ----------

import structlog
from functools import wraps

_log_meta8 = structlog.get_logger()
_orig_route = Meta8Cognitive.route_kernel


@wraps(_orig_route)
def _wrapped_route(
    self: Meta8Cognitive,
    problem_spec: Dict[str, Any],
    abstraction_level: int,
    *,
    trace_id: str | None = None,
    step: int | None = None,
) -> CognitiveRoute:
    out = _orig_route(
        self,
        problem_spec,
        abstraction_level,
        trace_id=trace_id,
        step=step,
    )
    _log_meta8.info(
        "meta8.route",
        trace_id=trace_id,
        step=step,
        module=__name__,
        cls=self.__class__.__name__,
        method="route_kernel",
        kernel_path=list(out.kernel_path),
        abstraction_level=out.abstraction_level,
    )
    return out


Meta8Cognitive.route_kernel = _wrapped_route  # type: ignore[method-assign]
