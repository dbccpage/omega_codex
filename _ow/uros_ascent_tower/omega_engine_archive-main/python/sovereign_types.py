"""
--- yaml
title: sovereign_types
file_name: sovereign_types.py
file_location: ~/anomalon/anomalon_kernel/domain/types/sovereign_types.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Sovereign Domain Types (DDD Value Objects)
Enforcing Invariance at the Type Level.
Bounded Context: Anomalon Kernel
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class SovereignTier:
    """
    A Value Object representing a UROS Level (e.g., 'UROS-20').
    Guarantees:
    1. Immutability (frozen=True)
    2. Equality (Based on value, not identity)
    """
    value: str

    def __post_init__(self):
        # Validation should happen at the Factory/Application boundary,
        # not by importing the Application engine here (Layer Violation).
        pass

    def __str__(self):
        return self.value

    def __repr__(self):
        return f"SovereignTier('{self.value}')"

@dataclass(frozen=True)
class InvarianceStatus:
    """
    Value Object for the 'Status' metadata (e.g., 'Diamond', 'Goo').
    """
    value: str


@dataclass(frozen=True)
class Aspect:
    """
    Value Object representing an Agent's identity in the Anomalon manifold.
    Used by domain agents to declare their name, description, and kind.
    """
    name: str
    description: str
    kind: str  # "Agent" | "Skill" | "Engine"

