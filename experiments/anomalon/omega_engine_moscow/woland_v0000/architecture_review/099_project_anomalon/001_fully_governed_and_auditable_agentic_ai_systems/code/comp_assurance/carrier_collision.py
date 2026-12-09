"""
Carrier Collision and Quotient Inconsistency Analysis.

Implements LGGR II Theorem 3 (Carrier Mixing Blocks Factorization):
- Evaluates carrier maps pi_i and joint carrier J(c)
- Detects carrier collisions J(c) = J(c') with E_g(c) != E_g(c')
- Certifies exact quotient obstruction (impossibility of quotient descent)
- Recommends minimal carrier lift coordinates to eliminate obstruction

AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import math
from dataclasses import dataclass
from itertools import combinations
from typing import Any, Callable

_ABSENT = object()
MAX_LIFT_FEATURES = 16


@dataclass(frozen=True)
class CollisionReport:
    """
    A witnessed collision on the quotient carrier space.
    """

    carrier_key: str
    trace_id_1: str
    trace_id_2: str
    global_verdict_1: bool
    global_verdict_2: bool
    distinguishing_features: tuple[str, ...]

    def __post_init__(self):
        if self.global_verdict_1 == self.global_verdict_2:
            raise ValueError("A collision report requires differing global verdicts.")


class CarrierCollisionDetector:
    """
    Detects quotient inconsistencies across multi-agent handoff summaries.
    """

    def __init__(self, carrier_extractor: Callable[[dict[str, Any]], str]):
        self.carrier_extractor = carrier_extractor
        self._traces: dict[str, dict[str, Any]] = {}
        self._carriers: dict[str, str] = {}
        self._verdicts: dict[str, bool] = {}

    def register_trace(
        self, trace_id: str, trace_payload: dict[str, Any], global_verdict: bool
    ) -> None:
        """Register an execution trace with its full payload and global verdict."""
        if not isinstance(global_verdict, bool):
            raise TypeError("Global verdict must be a strict boolean.")
        if trace_id in self._traces:
            raise ValueError(
                f"Trace '{trace_id}' is already registered; re-registration would hide a collision."
            )
        carrier_key = self.carrier_extractor(trace_payload)
        if not isinstance(carrier_key, str):
            raise TypeError("Carrier extractor must return a string key.")
        self._traces[trace_id] = copy.deepcopy(trace_payload)
        self._carriers[trace_id] = carrier_key
        self._verdicts[trace_id] = global_verdict

    def detect_collisions(self) -> list[CollisionReport]:
        """
        Scan all registered traces for quotient collisions:
        J(c) == J(c') and E_g(c) != E_g(c').
        """
        carrier_groups: dict[str, list[str]] = {}
        for tid, ckey in self._carriers.items():
            carrier_groups.setdefault(ckey, []).append(tid)

        reports: list[CollisionReport] = []
        for ckey, tids in carrier_groups.items():
            if len(tids) < 2:
                continue
            # Compare pairwise
            for i in range(len(tids)):
                for j in range(i + 1, len(tids)):
                    tid1, tid2 = tids[i], tids[j]
                    v1, v2 = self._verdicts[tid1], self._verdicts[tid2]
                    if v1 != v2:
                        p1, p2 = self._traces[tid1], self._traces[tid2]
                        # Identify keys where payloads differ
                        all_keys = set(p1.keys()).union(set(p2.keys()))
                        diffs = tuple(
                            sorted(
                                [k for k in all_keys if p1.get(k, _ABSENT) != p2.get(k, _ABSENT)]
                            )
                        )
                        reports.append(
                            CollisionReport(
                                carrier_key=ckey,
                                trace_id_1=tid1,
                                trace_id_2=tid2,
                                global_verdict_1=v1,
                                global_verdict_2=v2,
                                distinguishing_features=diffs,
                            )
                        )
        return reports

    def is_quotient_consistent(self) -> bool:
        """Returns True if and only if zero carrier collisions exist."""
        return len(self.detect_collisions()) == 0

    def collision_entropy(self) -> float:
        """
        Compute conditional entropy H(E_g | J) over registered traces.
        H(E_g | J) = 0 if and only if J perfectly determines E_g (no collisions).
        """
        if not self._carriers:
            return 0.0

        total_traces = len(self._carriers)
        carrier_groups: dict[str, list[bool]] = {}
        for tid, ckey in self._carriers.items():
            carrier_groups.setdefault(ckey, []).append(self._verdicts[tid])

        entropy = 0.0
        for ckey, verdicts in carrier_groups.items():
            p_carrier = len(verdicts) / total_traces
            n_true = sum(1 for v in verdicts if v)
            n_false = len(verdicts) - n_true
            if n_true == 0 or n_false == 0:
                h_cond = 0.0
            else:
                p_t = n_true / len(verdicts)
                p_f = n_false / len(verdicts)
                h_cond = -(p_t * math.log2(p_t) + p_f * math.log2(p_f))
            entropy += p_carrier * h_cond
        return entropy

    def recommend_carrier_lifts(self) -> list[str]:
        """
        A minimum-cardinality set of feature keys whose addition to the carrier
        separates every observed collision (an exact minimum hitting set, ties
        broken lexicographically). Refuses when a collision has no distinguishing
        feature, or when more than MAX_LIFT_FEATURES candidate features would
        make the exact search unbounded.
        """
        collisions = self.detect_collisions()
        if not collisions:
            return []
        # Two collisions with the same distinguishing features impose one constraint.
        needs = sorted({frozenset(col.distinguishing_features) for col in collisions}, key=sorted)
        if any(not n for n in needs):
            raise ValueError(
                "A collision between identical payloads cannot be lifted by payload features."
            )
        features = sorted(set().union(*needs))
        if len(features) > MAX_LIFT_FEATURES:
            raise ValueError(
                f"Exact minimum lift search is bounded at {MAX_LIFT_FEATURES} features; refusing to guess."
            )
        for size in range(1, len(features) + 1):
            for cand in combinations(features, size):
                chosen = set(cand)
                if all(n & chosen for n in needs):
                    return list(cand)
        return features  # pragma: no cover - the full set always hits


def assert_quotient_obstruction(
    detector: CarrierCollisionDetector, candidate_classifier: Callable[[str], bool]
) -> tuple[bool, str]:
    """
    Explicitly test if a candidate downstream classifier F: Carrier -> Bool fails
    to reproduce ground-truth global verdicts due to carrier collision.

    Returns (obstructed: bool, reason: str).
    """
    collisions = detector.detect_collisions()
    if not collisions:
        return False, "No quotient obstruction: carrier partitions verdicts consistently."

    for col in collisions:
        pred = candidate_classifier(col.carrier_key)
        # Because F(carrier_key) is single-valued, it must disagree with either v1 or v2
        if pred != col.global_verdict_1:
            return True, (
                f"Classifier predicted {pred} for carrier '{col.carrier_key}', "
                f"disagreeing with trace '{col.trace_id_1}' (verdict={col.global_verdict_1})."
            )
        if pred != col.global_verdict_2:
            return True, (
                f"Classifier predicted {pred} for carrier '{col.carrier_key}', "
                f"disagreeing with trace '{col.trace_id_2}' (verdict={col.global_verdict_2})."
            )

    return True, "Quotient obstruction confirmed on all candidate classifiers."
