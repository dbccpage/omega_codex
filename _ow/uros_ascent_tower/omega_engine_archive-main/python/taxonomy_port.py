"""
--- yaml
title: taxonomy_port
file_name: taxonomy_port.py
file_location: ~/anomalon/anomalon_kernel/domain/ports/taxonomy_port.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

# sovereign: anomalon_kernel/domain/ports/taxonomy_port.py
"""
TaxonomyPort Protocol
Port defining the boundary for taxonomy validation operations.
Validates UROS/Tier existence claims against the Canon.
"""

from dataclasses import dataclass
from typing import Dict, Protocol, runtime_checkable


@dataclass(frozen=True, slots=True)
class Invariant:
    """Immutable representation of a canonical invariant."""
    id: int
    name: str
    uros: str
    state: str
    description: str


@runtime_checkable
class TaxonomyPort(Protocol):
    """
    Protocol for taxonomy validation operations.

    The Authority on Naming and Existence.
    Validates if a claimed UROS/Tier exists in the Canon.
    """

    invariants: Dict[str, Invariant]

    def validate_uros(self, uros_claim: str) -> bool:
        """
        Checks if a UROS claim (e.g., 'UROS-20') exists in the Canon.

        Args:
            uros_claim: The UROS identifier to validate (e.g., 'UROS-20', 'Tier 42')

        Returns:
            True if the UROS exists in the Canon, False otherwise

        Example:
            >>> engine.validate_uros('UROS-20')
            True
            >>> engine.validate_uros('2 EUROS 2 12 14 X')
            False
        """
        ...

    def list_known_variants(self) -> None:
        """
        Prints all known invariants (scalars) from the Canon.

        Displays UROS identifier, name, and state for each invariant.
        """
        ...


__all__ = ["TaxonomyPort", "Invariant"]
