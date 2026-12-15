"""
--- yaml
title: void
file_name: void.py
file_location: ~/anomalon/anomalon_kernel/domain/
status: Mature
invariance_level: Tier 3
logic_system: Category Theory / DDD
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Generic, Protocol, TypeVar, runtime_checkable

# Canonical IAnomalon lives in morphism.py (Tier 0, Meta-10 Morphism Protocol).
# This module defines a simplified Topos protocol for DDD / sheaf contexts.
from anomalon_kernel.domain.primitives.morphism import IAnomalon  # noqa: F401 -- re-export canonical

P = TypeVar("P", contravariant=True)  # Domain (Intent)
R = TypeVar("R", covariant=True)  # Codomain (Manifestation)
S = TypeVar("S", covariant=True)
A = TypeVar("A")
B = TypeVar("B")
C = TypeVar("C")
D = TypeVar("D")


@runtime_checkable
class IToposMorphism(Protocol[P, R]):
    """
    The Topos Object: A simplified structure-preserving morphism for DDD contexts.

    NOTE: Differs from morphism.IAnomalon (Meta-10) which uses ParamSpec, EffectTag,
    and includes map/contramap/dimap/to_term/jsonl. This is the minimal Topos version
    with single-arg __call__ and no-arg verify().

    In our system, every 'Hardened Lambda' is a section of a sheaf.
    It must preserve the internal logic of the M10 Monad.
    """

    effect_tag: str  # e.g., 'PURE', 'SBE_STABLE', 'QUANTUM_RESISTANT'

    def __call__(self, input_data: P) -> R:
        """The Manifestation Map."""
        ...

    def verify(self) -> bool:
        """
        The Subobject Classifier (Omega).
        Returns True if the morphism commutes with the Meta-9 Constitution.
        """
        ...


@dataclass(frozen=True)
class HardenedLambda(Generic[P, R]):
    """A 'Glued' global section of the system's knowledge."""

    morphism: IToposMorphism[P, R]
    brier_score: float  # The calibrated confidence value

    def apply(self, x: P) -> R:
        """If the Topos is stable, the execution is instantaneous."""
        return self.morphism(x)


def compose(
    f: IToposMorphism[P, R],
    g: IToposMorphism[R, S],
) -> IToposMorphism[P, S]:
    """
    Compose two morphisms: (g . f)(x) = g(f(x)).
    The result is a thin wrapper; effect_tag and verify() delegate to the outer morphism.
    """

    class Composed:
        effect_tag: str = f"{f.effect_tag}>>{g.effect_tag}"

        def __call__(self, input_data: P) -> S:
            return g(f(input_data))

        def verify(self) -> bool:
            return f.verify() and g.verify()

    return Composed()


def dimap(
    f: IToposMorphism[B, C],
    pre: Callable[[A], B],
    post: Callable[[C], D],
) -> IToposMorphism[A, D]:
    """
    Profunctor dimap: adapt input with pre, output with post.
    dimap(f, pre, post)(a) = post(f(pre(a))).
    """

    class Dimapped:
        effect_tag: str = getattr(f, "effect_tag", "DIMAP")

        def __call__(self, input_data: A) -> D:
            return post(f(pre(input_data)))

        def verify(self) -> bool:
            return f.verify()

    return Dimapped()
