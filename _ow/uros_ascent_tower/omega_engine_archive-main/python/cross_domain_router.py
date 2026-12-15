"""
--- yaml
title: cross_domain_router
file_name: cross_domain_router.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/router/cross_domain_router.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Cross-Domain Classifier (Ω016).

Maps Problem Categorical Signature to Domain Tags and produces a Composition Plan
(e.g. "Compose Λ-052 (Sheaf) with Ω015 (Conformal)").

Input: CategoricalSignature from categorical_router.
Action: Map signature to Domain Tags (Physics, Geometry, Epistemics).
Output: Composition plan for which Lambdas/Omega rules to compose.

Source: Frontier 3 (Ω016), Meta-Loop activation.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, List, Sequence

try:
    from anomalon_kernel.omega_py.categorical_router import (
        CategoricalSignature,
    )
except ImportError:
    CategoricalSignature = Any  # type: ignore[misc, assignment]


class DomainTag(str, Enum):
    """High-level domain tags for routing."""
    PHYSICS = "physics"
    GEOMETRY = "geometry"
    EPISTEMICS = "epistemics"


@dataclass
class CompositionStep:
    """One primitive in the composition plan."""
    primitive_id: str
    name: str
    description: str = ""

    def __str__(self) -> str:
        return f"{self.primitive_id} ({self.name})"


@dataclass
class CompositionPlan:
    """Output of cross-domain routing: which primitives to compose."""
    domain_tags: List[DomainTag]
    steps: List[CompositionStep]
    explanation: str = ""

    def to_display(self) -> str:
        if not self.steps:
            return "No composition (unknown or fallback)"
        return "Compose " + " with ".join(str(s) for s in self.steps)


def _domain_to_tags(domains: Sequence[Any]) -> List[DomainTag]:
    """Map categorical domains to high-level DomainTags."""
    out: List[DomainTag] = []
    for d in domains:
        v = getattr(d, "value", d) if d is not None else ""
        if isinstance(v, str) and "physics" in v:
            if DomainTag.PHYSICS not in out:
                out.append(DomainTag.PHYSICS)
        elif isinstance(v, str) and ("logic" in v or "information" in v):
            if DomainTag.GEOMETRY not in out:
                out.append(DomainTag.GEOMETRY)
            if DomainTag.EPISTEMICS not in out:
                out.append(DomainTag.EPISTEMICS)
        elif isinstance(v, str) and "software" in v:
            if DomainTag.EPISTEMICS not in out:
                out.append(DomainTag.EPISTEMICS)
    return out


def _ops_to_tags(ops: Sequence[Any]) -> List[DomainTag]:
    """Infer domain tags from required categorical ops."""
    out: List[DomainTag] = []
    for op in ops:
        v = getattr(op, "value", op) if op is not None else ""
        if isinstance(v, str) and v in ("sheaf", "presheaf", "kan_extension"):
            if DomainTag.GEOMETRY not in out:
                out.append(DomainTag.GEOMETRY)
        if isinstance(v, str) and v == "decoherence":
            if DomainTag.PHYSICS not in out:
                out.append(DomainTag.PHYSICS)
        if isinstance(v, str) and v in ("limit", "colimit", "yoneda", "adjunction"):
            if DomainTag.EPISTEMICS not in out:
                out.append(DomainTag.EPISTEMICS)
    return out


_SHEAF = CompositionStep("Λ-052", "Sheaf", "Universal Coherence (Gluing)")
_CONFORMAL = CompositionStep("Ω015", "Conformal", "Conformal / Causal structure")
_INVARIANT = CompositionStep("KERNEL-1", "Invariant", "Noether Engine")
_FUSION = CompositionStep("KERNEL-15", "Fusion", "Colimit Synthesis")
_M5 = CompositionStep("M5", "Sheaf (M5)", "M5 Coherence")


def _build_plan(domain_tags: List[DomainTag], ops: Sequence[Any]) -> CompositionPlan:
    steps: List[CompositionStep] = []
    seen: set[str] = set()

    def add(s: CompositionStep) -> None:
        if s.primitive_id not in seen:
            seen.add(s.primitive_id)
            steps.append(s)

    if DomainTag.PHYSICS in domain_tags:
        add(_CONFORMAL)
    if DomainTag.GEOMETRY in domain_tags:
        add(_SHEAF)
    if DomainTag.EPISTEMICS in domain_tags and not steps:
        add(_INVARIANT)

    if ops:
        for op in ops:
            v = getattr(op, "value", op) if op is not None else ""
            if v == "sheaf":
                add(_M5)
            elif v == "colimit":
                add(_FUSION)

    if not steps:
        steps = [_INVARIANT]

    explanation = "Domain tags: " + ", ".join(t.value for t in domain_tags)
    return CompositionPlan(domain_tags=domain_tags, steps=steps, explanation=explanation)


def route(signature: CategoricalSignature) -> CompositionPlan:
    """
    Route a problem categorical signature to domain tags and a composition plan.
    """
    domains = getattr(signature, "domains", []) or []
    ops = getattr(signature, "required_ops", []) or []

    domain_tags = _domain_to_tags(domains)
    for t in _ops_to_tags(ops):
        if t not in domain_tags:
            domain_tags.append(t)
    if not domain_tags:
        domain_tags = [DomainTag.EPISTEMICS]

    return _build_plan(domain_tags, ops)


def route_from_dict(signature_dict: dict) -> CompositionPlan:
    """Route from a serialized signature (e.g. from genealogy)."""
    domain_vals = signature_dict.get("domains") or []
    op_vals = signature_dict.get("required_ops") or []

    domain_tags = list(_domain_to_tags(domain_vals))
    for v in op_vals:
        s = v if isinstance(v, str) else getattr(v, "value", str(v))
        if s in ("sheaf", "presheaf", "kan_extension") and DomainTag.GEOMETRY not in domain_tags:
            domain_tags.append(DomainTag.GEOMETRY)
        if s == "decoherence" and DomainTag.PHYSICS not in domain_tags:
            domain_tags.append(DomainTag.PHYSICS)
    if not domain_tags:
        domain_tags = [DomainTag.EPISTEMICS]

    return _build_plan(domain_tags, op_vals)
