"""
--- yaml
title: types
file_name: types.py
file_location: anomalon_kernel/domain/invariants/types.py
status: Diamond
invariance_level: Tier 1
logic_system: Category Theory / Type Theory
substrate: Python (Protocols)
description: |
  Canonical Type Definitions for the Anomalon Kernel.
  Resolves the "Functor Conflict" (MapFunctor vs CatFunctor).
  
  - MapFunctor: Endofunctor on Types (Haskell/FP style).
  - CatFunctor: Functor between Categories (Math/Symbolic style).
---
"""

from typing import Callable, Generic, Protocol, TypeVar

# Type Variables
A = TypeVar("A", covariant=True)
B = TypeVar("B")
Ob = TypeVar("Ob", contravariant=True)
Mor = TypeVar("Mor", contravariant=True)
T = TypeVar("T")

# ---------------------------------------------------------------------------
# MapFunctor (The "Programmer's Functor")
# ---------------------------------------------------------------------------

class MapFunctor(Protocol[A]):
    """
    Endofunctor on the Category of Types (Hask/PyType).
    
    Structure:
    - map: (A -> B) -> F[A] -> F[B]
    """
    def map(self, f: Callable[[A], B]) -> "MapFunctor[B]":
        """Lift a function into the functor context."""
        ...

# ---------------------------------------------------------------------------
# CatFunctor (The "Mathematician's Functor")
# ---------------------------------------------------------------------------

class CatFunctor(Protocol[Ob, Mor, T]):
    """
    Functor between arbitrary Categories C -> D.
    
    Structure:
    - F_obj: Ob(C) -> Ob(D)
    - F_mor: Hom(a,b) -> Hom(Fa, Fb)
    """
    def apply_object(self, c: Ob) -> T:
        """Map an object c in C to F(c) in D."""
        ...

    def apply_morphism(self, f: Mor) -> Callable[[T], T]:
        """Map a morphism f in C to F(f) in D."""
        ...
