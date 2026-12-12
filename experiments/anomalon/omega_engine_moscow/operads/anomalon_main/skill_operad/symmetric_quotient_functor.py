from __future__ import annotations

from itertools import permutations
from typing import Dict, List, Tuple, Optional, Set
from collections import defaultdict
from dataclasses import dataclass, field
import json
from .coloured_operad import ColouredOperad, Operation, Colour, CompositionKey
from .quotient_operad import QuotientFunctor, EvidenceLedger, ResidualEvidence, congruence_key
from .symmetric_quotient_support import admissible_permutations, orbit_report


class SymmetricQuotientFunctor(QuotientFunctor):
    """
    Normalize permutations generated from one explicitly equivariant operation.

    Separate declared operations are never merged by scalar residual similarity.
    """

    def __init__(self, concrete: ColouredOperad, min_instances: int = 3):
        from .symmetric_orbit_engine import SymmetricOrbitEngine

        super().__init__(concrete, min_instances)
        self.orbit_engine = SymmetricOrbitEngine(concrete)
        self.orbit_engine.ensure_all_orbits()

    def _build_classes(self) -> None:
        """Preserve each declared orbit representative as its own operation."""
        self._classes.clear()
        self._candidate_classes.clear()
        self._repr.clear()
        seen_canon: Set[str] = set()
        for op_id, op in self.concrete.operations.items():
            if op_id.startswith("id_"):
                continue
            canon = self.orbit_engine.canonical(op_id)
            if canon in seen_canon:
                continue
            seen_canon.add(canon)
            ledger = self.ledgers.get(canon) or self.ledgers.get(op_id)
            residual = (
                ledger.residual_class()
                if ledger is not None and ledger.is_stable(self.min_instances)
                else op.residual_effect
            )
            self._candidate_classes[congruence_key(op, residual)].append(canon)
            self._classes["orbit", canon].append(canon)
            for orbit_member in self.orbit_engine.orbits.get(canon, {canon}):
                self._repr[orbit_member] = canon

    def build_meta_operad(self, name: str = "MetaSkillOperad") -> ColouredOperad:
        self._build_classes()
        meta = ColouredOperad(name)
        for c in self.concrete.colours:
            meta.add_colour(c)
        for members in self._classes.values():
            cid = members[0]
            operation = self.concrete.operations[cid]
            meta.add_operation(
                op_id=cid,
                name=operation.name,
                source_colours=[colour.name for colour in operation.source],
                target_colour=operation.target.name,
                equivariant=operation.equivariant,
                residual_effect=operation.residual_effect,
            )
        for ck, result in self.concrete.composition.items():
            outer_m = self._repr.get(ck.outer, ck.outer)
            inner_m = self._repr.get(ck.inner, ck.inner)
            result_m = self._repr.get(result, result)
            if (
                outer_m in meta.operations
                and inner_m in meta.operations
                and (result_m in meta.operations)
            ):
                comp_res = meta.add_composition(outer_m, ck.slot, inner_m, result_m)
                if comp_res.is_err:
                    pass
        meta.ensure_units()
        self.meta = meta
        return meta
