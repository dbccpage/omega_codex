from __future__ import annotations

from itertools import permutations
from typing import Dict, List, Tuple, Optional, Set
from collections import defaultdict
from dataclasses import dataclass, field
import json
from .coloured_operad import ColouredOperad, Operation, Colour, CompositionKey
from .quotient_operad import QuotientFunctor, EvidenceLedger, ResidualEvidence, congruence_key


def admissible_permutations(source: List[Colour]) -> List[Tuple[int, ...]]:
    """Return only those Ïƒ âˆˆ S_n that preserve colour equality."""
    n = len(source)
    admissible = []
    for Ïƒ in permutations(range(n)):
        if all((source[i] == source[Ïƒ[i]] for i in range(n))):
            admissible.append(Ïƒ)
    return admissible


def orbit_report(engine: SymmetricOrbitEngine) -> dict:
    non_trivial = {k: sorted(v) for k, v in engine.orbits.items() if len(v) > 1 and k == min(v)}
    return {
        "non_trivial_orbits": non_trivial,
        "total_ops_with_orbits": len(engine.orbits),
        "authority_effect": "None",
    }


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .symmetric_orbit_engine import SymmetricOrbitEngine
