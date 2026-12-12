from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Tuple, Optional, Set, Any
from collections import defaultdict
import json
import math
from .quotient_operad_support import congruence_key, load_ledgers_from_trace


class QuotientFunctor:
    """
    Q : O_concrete -> O_meta

    Computes possible comparison families but preserves every concrete
    operation. A true quotient needs a separately replayed compatibility proof
    for semantics and composition; this package does not yet have one.
    """

    def __init__(self, concrete: ColouredOperad, min_instances: int = 3):
        from .evidence_ledger import EvidenceLedger

        self.concrete = concrete
        self.min_instances = min_instances
        self.ledgers: Dict[str, EvidenceLedger] = {}
        self._classes: Dict[Tuple, List[str]] = defaultdict(list)
        self._candidate_classes: Dict[Tuple, List[str]] = defaultdict(list)
        self._repr: Dict[str, str] = {}
        self.meta: Optional[ColouredOperad] = None

    def record(self, skill_id: str, run_id: str, phi_before: float, phi_after: float) -> None:
        from .evidence_ledger import EvidenceLedger

        if skill_id not in self.ledgers:
            self.ledgers[skill_id] = EvidenceLedger(skill_id)
        self.ledgers[skill_id].add(run_id, phi_before, phi_after)

    def _build_classes(self) -> None:
        self._classes.clear()
        self._candidate_classes.clear()
        self._repr.clear()
        for op_id, op in self.concrete.operations.items():
            if op_id.startswith("id_"):
                continue
            ledger = self.ledgers.get(op_id)
            residual = (
                ledger.residual_class()
                if ledger is not None and ledger.is_stable(self.min_instances)
                else op.residual_effect
            )
            self._candidate_classes[congruence_key(op, residual)].append(op_id)
            self._classes["operation", op_id].append(op_id)
            self._repr[op_id] = op_id

    def congruent(self, op_a: str, op_b: str) -> bool:
        """Return only definitional identity; no semantic quotient is minted."""
        return op_a == op_b and op_a in self.concrete.operations

    def build_meta_operad(self, name: str = "MetaSkillOperad") -> ColouredOperad:
        """
        Construct an identity-preserving comparison operad.

        Distinct operations remain distinct. Candidate groups are available in
        ``report`` for future independent equivalence checking.
        """
        from .coloured_operad import ColouredOperad

        self._build_classes()
        meta = ColouredOperad(name)
        for c in self.concrete.colours:
            meta.add_colour(c)
        for members in self._classes.values():
            cid = members[0]
            concrete_operation = self.concrete.operations[cid]
            meta.add_operation(
                op_id=cid,
                name=concrete_operation.name,
                source_colours=[colour.name for colour in concrete_operation.source],
                target_colour=concrete_operation.target.name,
                equivariant=concrete_operation.equivariant,
                residual_effect=concrete_operation.residual_effect,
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

    def cull_list(self) -> List[str]:
        """
        No concrete skill is deletable from scalar residual observations.
        """
        return []

    def report(self) -> dict:
        if self.meta is None:
            self.build_meta_operad()
        return {
            "concrete_ops": len([k for k in self.concrete.operations if not k.startswith("id_")]),
            "meta_ops": len([k for k in self.meta.operations if not k.startswith("id_")]),
            "certified_classes": {},
            "candidate_classes": {
                str(k): v for k, v in self._candidate_classes.items() if len(v) > 1
            },
            "culled": self.cull_list(),
            "automatic_merges_enabled": False,
            "candidate_class_ceiling": "same signature/residual observations only; no behavioral or composition congruence established",
            "observation_claim_effect": {
                "contractivity": False,
                "equivalence": False,
                "promotion": False,
            },
            "refusals_count": len(self.meta.refusals),
            "refusals": [
                {"outer": r.outer, "slot": r.slot, "inner": r.inner, "message": r.message}
                for r in self.meta.refusals
            ],
            "authority_effect": "None",
        }


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .coloured_operad_coloured_operad import ColouredOperad
