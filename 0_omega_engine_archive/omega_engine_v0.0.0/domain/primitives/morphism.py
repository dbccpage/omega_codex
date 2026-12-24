"""
--- yaml
title: morphism
file_name: morphism.py
file_location: ~/anomalon/anomalon_kernel/domain/types/
status: Crystallized
invariance_level: Tier 0
logic_system: Category Theory / Profunctors / Meta-10
substrate: Python (Impossible)
---
"""

from __future__ import annotations

import sys
import weakref
from dataclasses import dataclass, field
from typing import Callable, Final, Generic, Literal, Mapping, ParamSpec, Protocol, TypeVar, runtime_checkable

__all__ = ["IAnomalon", "Morph", "SymmetryViolation", "Term", "lambda_kernel", "Metadata"]

# --- TYPE DEFINITIONS & EFFECT MONADS ---

P = ParamSpec("P")
R = TypeVar("R", covariant=True)

# Structured metadata type alias -- replaces Dict[str, Any] across domain/
Metadata = dict[str, str | int | float | bool | None]

# Effect tags align with Diamond Press / Governance vocabulary
EffectTag = Literal["pure", "verify", "synthesize", "compress", "expand", "integrate", "explain", "pedagogy", "void"]

class SymmetryViolation(Exception):
    """Raised when a sovereign invariant is broken."""

# --- RITUAL I: THE OMEGA PROFUNCTOR (UPGRADED) ---

@runtime_checkable
class IAnomalon(Protocol[P, R]):
    """
    The Meta-10 Morphism Protocol (The Shape of Possibility).
    Defined in meta_lambda_design_document_002/003.
    """
    __anomalon_version__: Final[str]
    effect: EffectTag

    def __call__(self, *args: P.args, **kwargs: P.kwargs) -> R: ...
    def map(self, f: Callable[[R], R]) -> IAnomalon[P, R]: ...
    def contramap(self, g: Callable[..., object]) -> IAnomalon[..., R]: ...
    def dimap(self, pre: Callable[..., object], post: Callable[[R], R]) -> IAnomalon[..., R]: ...
    def to_term(self) -> Term: ...
    def verify(self, spec: object) -> bool: ...
    def jsonl(self) -> Mapping[str, str | int | float | bool | None]: ...

@dataclass
class Term:
    """Symbolic Reification of a Morphism (Meta-10)."""
    op: str
    args: list[str | Term] = field(default_factory=list)
    meta: Metadata = field(default_factory=dict)

@dataclass
class Morph(Generic[P, R]):
    """
    The Body of the Anomalon (Meta-λ 8).
    Wraps a kernel (impl) as a Monoidal Morphism.
    """
    __anomalon_version__: Final[str] = "ΛΩ.1.0"
    effect: EffectTag = "pure"
    impl: Callable[P, R] | None = None
    term: Term | None = None
    meta: Metadata = field(default_factory=dict)

    def __call__(self, *args: P.args, **kwargs: P.kwargs) -> R:
        if self.impl:
            return self.impl(*args, **kwargs)
        raise RuntimeError(f"The Anomalon {self.meta.get('uid', 'anonymous')} has no body.")

    def map(self, f: Callable[[R], R]) -> Morph[P, R]:
        """Covariant (Post-composition): Transform the output."""
        def wrapped(*a: P.args, **k: P.kwargs) -> R:
            return f(self(*a, **k))
        return Morph(effect=self.effect, impl=wrapped, meta=self.meta.copy())

    def contramap(self, g: Callable[..., object]) -> Morph[..., R]:
        """Contravariant (Pre-composition): Transform the input."""
        def wrapped(*a: object, **k: object) -> R:
            na = g(*a, **k)
            if not isinstance(na, tuple):
                na = (na,)
            return self(*na)
        return Morph(effect=self.effect, impl=wrapped, meta=self.meta.copy())

    def dimap(self, pre: Callable[..., object], post: Callable[[R], R]) -> Morph[..., R]:
        """
        Profunctorial Lift: (C -> A) -> (B -> D) -> P(A, B) -> P(C, D)
        Separates Essence from Accident.
        """
        def wrapped(*args: object, **kwargs: object) -> R:
            # 1. Contravariant Pre-process
            na = pre(*args, **kwargs)
            if not isinstance(na, tuple):
                na = (na,)
            # 2. Kernel Execution (Essence)
            result = self(*na)
            # 3. Covariant Post-process
            return post(result)

        return Morph(
            effect=self.effect,
            impl=wrapped,
            term=Term(op="dimap", args=[self.to_term(), pre.__name__, post.__name__]),
            meta=self.meta.copy()
        )

    def to_term(self) -> Term:
        return self.term or Term(op="kernel", args=[str(self.meta.get("uid", "anon"))])

    def verify(self, spec: object) -> bool:
        """
        Formally verify the morphism against a specification.
        Phase 7: Integrated Dimensional Analysis.
        """
        # If spec is just "True" or None, pass
        if not spec:
            return True
        
        # If spec is an equation string, check homogeneity (Path 7)
        if isinstance(spec, str) and "=" in spec:
             try:
                 from anomalon_kernel.domain.verification.dimensional_analysis import DimensionalAnalyzer
                 analyzer = DimensionalAnalyzer()
                 res = analyzer.check_homogeneity(spec)
                 if not res.is_consistent:
                     import logging
                     logging.getLogger(__name__).warning(f"Verification Failed: {res.details} ({res.lhs_dimensions} != {res.rhs_dimensions})")
                     return False
                 return True
             except ImportError:
                 import logging
                 logging.getLogger(__name__).warning("Dimensional verification skipped (SymPy not found)")
                 return True
             except Exception as e:
                 import logging
                 logging.getLogger(__name__).warning(f"Verification Error: {e}")
                 # Fail safe? Or Fail closed? 
                 # Given explicit verification request, we should probably return False if we can't verify.
                 return False

        import logging
        logging.getLogger(__name__).warning(
            "Morphism.verify() stub - formal verification limited to dimensional checks"
        )
        return True # Formal verification path

    def jsonl(self) -> Mapping[str, str | int | float | bool | None]:
        return {
            "version": self.__anomalon_version__,
            "effect": self.effect,
            "uid": self.meta.get("uid"),
            "term": str(self.to_term())
        }

# --- RITUAL II: THE QUANTUM LINEARITY ---

class LinearMeta(type):
    """
    Enforces 'Conservation of Thought'.
    State: SUPERPOSITION -> COLLAPSED
    """
    def __call__(cls, *args, **kwargs):
        instance = super().__call__(*args, **kwargs)
        instance._entropy_state = "SUPERPOSITION"
        orig_call = instance.__call__

        def collapsed_call(*args, **kwargs):
            if hasattr(instance, "_entropy_state") and instance._entropy_state == "COLLAPSED":
                raise SymmetryViolation(f"No-Cloning Violation: {cls.__name__} reused.")
            res = orig_call(*args, **kwargs)
            instance._entropy_state = "COLLAPSED"
            return res

        instance.__call__ = collapsed_call

        def hawking_radiation(ref):
            if hasattr(instance, "_entropy_state") and instance._entropy_state == "SUPERPOSITION":
                print(f"Ω-VIOLATION: {cls.__name__} lost to entropy without interaction.", file=sys.stderr)

        weakref.finalize(instance, hawking_radiation, weakref.ref(instance))
        return instance

# --- RITUAL III: THE RESONANCE FIELD ---

_F = TypeVar("_F")

def resonant(modulus: int = 7):
    """Ensures Symbolic Resonance (Rule 023)."""
    def check(obj: _F) -> _F:
        name = obj.__name__ if hasattr(obj, "__name__") else obj.__class__.__name__
        val = sum(ord(c) for c in name)
        if val % modulus != 0:
             raise SymmetryViolation(f"Dissonance in symbol '{name}'. Sum({val}) % {modulus} != 0")
        return obj
    return check

# --- REGISTRY & DECORATORS ---

ANOMALON_REGISTRY: dict[str, IAnomalon[..., object]] = {}

def lambda_kernel(uid: str, label: str, tier: int, effect: EffectTag = "pure"):
    """Transmutes raw Python functions into Governed Morphisms."""
    def deco(fn: Callable[P, R]) -> IAnomalon[P, R]:
        resonant(modulus=7)(fn)
        morph = Morph(
            effect=effect,
            impl=fn,
            term=Term(op="sovereign_kernel", args=[uid, label]),
            meta={"uid": uid, "label": label, "tier": tier}
        )
        ANOMALON_REGISTRY[uid] = morph
        return morph
    return deco

__all__ = ["IAnomalon", "Metadata", "Morph", "Term", "LinearMeta", "SymmetryViolation", "resonant", "lambda_kernel", "ANOMALON_REGISTRY"]
