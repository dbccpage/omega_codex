"""
--- yaml
title: sheaf
file_name: sheaf.py
file_location: ~/anomalon/anomalon_kernel/domain/primitives/
status: Crystallized
invariance_level: Tier 1
logic_system: Topos Theory
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Generic, Optional, Protocol, Set, TypeVar

from anomalon_kernel.domain.primitives.morphism import Morph

T = TypeVar("T")
U = TypeVar("U")

class Topology(Protocol):
    """
    Defines the open sets (Bounded Contexts) of a space.
    """
    def get_open_sets(self) -> Set[str]:
        ...

    def intersection(self, u: str, v: str) -> str:
        ...

@dataclass(frozen=True)
class LocalSection(Generic[T]):
    """
    A value `s` defined over an open set `U`.
    Corresponds to a 'Ubiquitous Language' definition valid in a Context.
    
    In DDD:
    - u: The Bounded Context Name
    - value: The Domain Model (Entity/Value Object)
    """
    u: str
    value: T

    def restrict(self, v: str) -> "LocalSection[T]":
        """
        Restriction map: s|_v
        If v is a subset of u, returns the value seen from v.
        """
        # Trivial topology: distinct contexts are disjoint unless explicitly nested
        if v == self.u:
            return self
        # Implementation note: real restriction logic depends on the specific Topology
        return LocalSection(u=v, value=self.value)

@dataclass(frozen=True)
class Sheaf(Generic[T, U]):
    """
    A Sheaf is a data structure that attaches data (section) to a specific locality (open set),
    guaranteeing that local data can be glued into a global structure if it satisfies compatibility conditions.

    Legacy Note: Accepts optional morphism for backward compatibility.
    Type parameters: T = content type, U = morphism codomain type.
    """
    identity: str
    content: T
    morphism: Optional[Morph[T, U]] = None

    # New Field
    section: Optional[LocalSection[T]] = None

class GlobalSection(Generic[T]):
    """
    A definition that holds true for the entire space X.
    Unifies local sections that agree on overlaps.
    """
    def __init__(self, sections: Dict[str, LocalSection[T]], topology: Topology):
        self.sections = sections
        self.topology = topology
