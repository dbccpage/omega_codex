from __future__ import annotations

from itertools import permutations
from typing import Dict, List, Tuple, Optional, Set
from collections import defaultdict
from dataclasses import dataclass, field
import json
from .coloured_operad import ColouredOperad, Operation, Colour, CompositionKey
from .quotient_operad import QuotientFunctor, EvidenceLedger, ResidualEvidence, congruence_key
from .symmetric_quotient_support import admissible_permutations, orbit_report


class SymmetricOrbitEngine:
    """
    Materialises (or collapses) admissible S_n-orbits of operations.
    """

    def __init__(self, operad: ColouredOperad):
        self.operad = operad
        self.orbits: Dict[str, Set[str]] = {}
        self.repr: Dict[str, str] = {}

    def generate_orbit(self, op_id: str) -> Set[str]:
        op = self.operad.operations.get(op_id)
        if op is None:
            return set()
        if op.arity <= 1 or not op.equivariant:
            self.orbits[op_id] = {op_id}
            self.repr[op_id] = op_id
            return {op_id}
        orbit = {op_id}
        for Ïƒ in admissible_permutations(op.source):
            if Ïƒ == tuple(range(op.arity)):
                continue
            new_id = self.operad.permute(op_id, Ïƒ)
            if new_id:
                orbit.add(new_id)
        canon = min(orbit)
        for m in orbit:
            self.orbits[m] = orbit
            self.repr[m] = canon
        return orbit

    def ensure_all_orbits(self) -> None:
        for op_id in list(self.operad.operations):
            if not op_id.startswith("id_"):
                self.generate_orbit(op_id)

    def canonical(self, op_id: str) -> str:
        return self.repr.get(op_id, op_id)
