"""
--- yaml
title: meta10_axioms
file_name: meta10_axioms.py
file_location: anomalon_kernel/domain/governance/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

META10: PRE-DISTINCTION (The Anomalon)
======================================

"Before any Lambda, before any Tier, before any Field --
 there is the capacity to draw a distinction."

This module defines the minimal vocabulary and thin-waist ABI types.
No policy here -- just the shapes. Policy lives in meta9_rules.py.

Reuses existing CognitionMode and EmbodimentAnchor from
anomalon_kernel.domain.invariants.embodiment (Sprint 150).

Design principles:
  - Frozen dataclasses (immutable, hashable)
  - No external dependencies (stdlib only)
  - Serializable to JSON via dataclasses.asdict()
  - Every type is a value object (no hidden state)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple

# Re-export existing 4E types -- single source of truth
from anomalon_kernel.domain.invariants.embodiment import (
    CognitionMode,
    EmbodimentAnchor,
)

__all__ = [
    # Re-exports from embodiment
    "CognitionMode",
    "EmbodimentAnchor",
    # Meta10 core notions
    "Meta10Axioms",
    "Distinction",
    "Field",
    "Route",
    "LawRef",
    "TypeRef",
    "Signature",
    "Evidence",
    "Intent",
    "KernelCall",
    "KernelResult",
    # Shape assertions
    "assert_signature_shape",
    "assert_intent_dual_header",
    # Decorators
    "signature",
]


# ---- Meta10 core notions ----


@dataclass(frozen=True)
class Distinction:
    """An unambiguous marker separating marked/unmarked or this/that.

    The most primitive act: drawing a line. Everything else follows.
    Spencer-Brown's Laws of Form: "Draw a distinction."
    """

    label: str
    meta: Dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class Field:
    """A domain of discourse where distinctions live.

    Not a physics field -- a conceptual space. Examples:
      - "category_theory" (the catkit field)
      - "pedagogy" (the education field)
      - "detection" (the scam detection field)
    """

    name: str
    properties: Dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class Route:
    """A planned traversal: Intent -> Route -> Kernel calls.

    Serializable path through the lambda universe.
    """

    path: Tuple[str, ...]  # e.g., ("lambda-050", "lambda-058")
    constraints: Tuple[str, ...] = ()
    rationale: Optional[str] = None


@dataclass(frozen=True)
class LawRef:
    """Reference to a law/invariant by canonical name.

    Examples: "monad.associativity", "yoneda.bijection", "d_squared_zero"
    """

    name: str
    version: Optional[str] = None


@dataclass(frozen=True)
class TypeRef:
    """A lightweight, serializable type descriptor for the ABI.

    Not a runtime type -- a *name* for a type boundary.
    Examples: TypeRef("Adjunction", ("L", "R")), TypeRef("Free", ("F", "A"))
    """

    name: str
    args: Tuple[str, ...] = ()


@dataclass(frozen=True)
class Signature:
    """The kernel boundary contract -- the 'thin waist' at runtime.

    Every lambda kernel exposes a Signature. The governance layer
    validates Signatures against Meta9 rules.

    The `tier` field is an integer (0-based) mapping to CosmicTier ordinals.
    The `embodiment` field references the existing EmbodimentAnchor from
    anomalon_kernel.domain.invariants.embodiment.
    """

    id: str  # "lambda-058"
    tier: int  # 0..9 mapping to CosmicTier ordinals
    inputs: Tuple[TypeRef, ...]
    outputs: Tuple[TypeRef, ...]
    laws: Tuple[LawRef, ...]  # laws this kernel promises to satisfy
    embodiment_mode: CognitionMode  # RULE 004: 4E mode for this tier


@dataclass
class Evidence:
    """Provenance and verification artifacts.

    Open-ended container for hashes, seeds, counters, proof URIs.
    """

    items: Dict[str, Any] = field(default_factory=dict)
    proofs: List[str] = field(default_factory=list)
    notes: Optional[str] = None


@dataclass(frozen=True)
class Intent:
    """Request at the orchestrator layer.

    Dual-Header Protocol (RULE 009) requires two orthogonal headers:
      - analyst_header: human/task intent (what you want)
      - sovereign_header: governed/skill header (how it's routed)
    """

    analyst_header: str
    sovereign_header: str
    purpose: Optional[str] = None
    meta: Dict[str, Any] = field(default_factory=dict)


@dataclass
class KernelCall:
    """A request to invoke a lambda kernel."""

    signature: Signature
    intent: Intent
    route: Route
    payload: Dict[str, Any]
    evidence: Optional[Evidence] = None


@dataclass
class KernelResult:
    """Response from a lambda kernel invocation."""

    payload: Dict[str, Any]
    evidence: Evidence
    trace: Dict[str, Any] = field(default_factory=dict)
    ok: bool = True


# ---- Minimal shape checks (no policies) ----


def assert_signature_shape(sig: Signature) -> None:
    """Validate structural invariants of a Signature.

    Raises ValueError if the signature is malformed.
    No policy checks -- just shape.
    """
    if not sig.id or not isinstance(sig.id, str):
        raise ValueError("Signature.id must be a non-empty string")
    if sig.tier < 0:
        raise ValueError("Signature.tier must be >= 0")
    if not sig.outputs:
        raise ValueError("Signature.outputs must be non-empty")


def assert_intent_dual_header(intent: Intent) -> None:
    """Validate the Dual-Header Protocol shape.

    Both headers must be present and non-empty.
    """
    if not intent.analyst_header or not intent.sovereign_header:
        raise ValueError(
            "Intent must include both analyst_header and sovereign_header"
        )


# ---- Decorators ----


def signature(
    id: str,
    tier: int,
    inputs: Tuple[TypeRef, ...] = (),
    outputs: Tuple[TypeRef, ...] = (),
    laws: Tuple[LawRef, ...] = (),
    embodiment_mode: CognitionMode = CognitionMode.ENACTED,
) -> Any:
    """Decorator to attach a Meta10 Signature to a function.

    Enforces assert_signature_shape() at definition time.
    """
    def decorator(func: Any) -> Any:
        sig = Signature(
            id=id,
            tier=tier,
            inputs=inputs,
            outputs=outputs,
            laws=laws,
            embodiment_mode=embodiment_mode,
        )
        assert_signature_shape(sig)
        func.__meta10_signature__ = sig
        return func

    return decorator


# ---- Meta10 orchestration (predistinction) ----


class Meta10Axioms:
    """Predistinction layer: evaluates problem_spec and returns constraints envelope."""

    def evaluate(
        self, problem_spec: dict, *, trace_id: str | None = None, step: int | None = None
    ) -> dict:
        """Return constraints/rationale envelope for downstream Meta-9 and kernel."""
        # Minimal: pass-through with default constraints
        return {
            "safety": "strict",
            "max_cost": 3,
            "rationale": "Predistinction: code-quality audit with safety=STRICT",
        }


# Emit wrapper (non-invasive): logs then calls original
import structlog
from functools import wraps

_log_meta10 = structlog.get_logger()

_orig_evaluate = Meta10Axioms.evaluate


@wraps(_orig_evaluate)
def _wrapped_evaluate(self: Meta10Axioms, *args: object, **kwargs: object) -> dict:
    trace_id = kwargs.pop("trace_id", None)
    step = kwargs.pop("step", None)
    out = _orig_evaluate(self, *args, **kwargs)
    _log_meta10.info(
        "meta10.decision",
        trace_id=trace_id,
        step=step,
        module=__name__,
        cls=self.__class__.__name__,
        method="evaluate",
        constraints=out if isinstance(out, dict) else {"_repr": str(out)},
        rationale=out.get("rationale", "Predistinction applied") if isinstance(out, dict) else "Predistinction applied",
    )
    return out


Meta10Axioms.evaluate = _wrapped_evaluate  # type: ignore[method-assign]
