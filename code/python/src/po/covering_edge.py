"""Covering-edge descent, saturated-chain presheaves, and Prime Triad routing.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

from po.core import (
    Accepted,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_vector,
)


NodeId = str


@dataclass(frozen=True)
class FinitePoset:
    """Finite partially ordered set with covering relation (Hasse diagram)."""

    nodes: Tuple[NodeId, ...]
    covering_edges: Tuple[Tuple[NodeId, NodeId], ...]  # (lower, upper) where lower <* upper

    def __post_init__(self) -> None:
        node_set = set(self.nodes)
        if len(node_set) != len(self.nodes):
            raise ValueError("Duplicate node IDs in poset")
        for u, v in self.covering_edges:
            if u not in node_set or v not in node_set:
                raise ValueError(f"Covering edge ({u}, {v}) references unknown node")
            if u == v:
                raise ValueError(f"Self-loop covering edge ({u}, {u}) is invalid in a strict poset")

    @classmethod
    def diamond(cls) -> FinitePoset:
        """Diamond poset: 0 < 1, 0 < 2, 1 < 3, 2 < 3."""
        return cls(
            nodes=("0", "1", "2", "3"),
            covering_edges=(("0", "1"), ("0", "2"), ("1", "3"), ("2", "3")),
        )

    @classmethod
    def pentagon(cls) -> FinitePoset:
        """Pentagon poset: 0 < 1 < 3, 0 < 2 < 3."""
        return cls(
            nodes=("0", "1", "2", "3"),
            covering_edges=(("0", "1"), ("1", "3"), ("0", "2"), ("2", "3")),
        )

    def chains_between(self, start: NodeId, end: NodeId) -> List[List[NodeId]]:
        """Find all saturated chains of covering edges between start and end."""
        adj: Dict[NodeId, List[NodeId]] = {n: [] for n in self.nodes}
        for u, v in self.covering_edges:
            adj[u].append(v)

        results: List[List[NodeId]] = []

        def dfs(curr: NodeId, path: List[NodeId]) -> None:
            if curr == end:
                results.append(list(path))
                return
            for nxt in adj[curr]:
                if nxt not in path:
                    path.append(nxt)
                    dfs(nxt, path)
                    path.pop()

        dfs(start, [start])
        return results


@dataclass(frozen=True)
class CurvatureCochain:
    """Degree-2 curvature cochain K_{c,b,a} measuring non-functorial composition defect."""

    triples: Tuple[Tuple[NodeId, NodeId, NodeId], ...]
    values: Tuple[Fraction, ...]

    def __post_init__(self) -> None:
        qvals = require_vector(self.values, "CurvatureCochain.values")
        if len(self.triples) != len(qvals):
            raise ValueError(f"Triples count {len(self.triples)} != values count {len(qvals)}")
        object.__setattr__(self, "values", qvals)

    def get_defect(self, a: NodeId, b: NodeId, c: NodeId) -> Fraction:
        for triple, val in zip(self.triples, self.values):
            if triple == (a, b, c):
                return val
        return Fraction(0)

    def is_flat(self) -> bool:
        return all(v == 0 for v in self.values)


def compute_operator_cocycle_bianchi(
    quadruple_defects: Sequence[object],
) -> Fraction:
    """Evaluate discrete Regge-Bianchi coboundary δ_2 K on a 4-simplex / quadruple."""
    # δ_2 K = K(1, 2, 3) - K(0, 2, 3) + K(0, 1, 3) - K(0, 1, 2)
    qdefects = require_vector(quadruple_defects, "quadruple_defects")
    if len(qdefects) != 4:
        raise ValueError(f"Quadruple must have exactly 4 face curvature values, got {len(qdefects)}")
    k123, k023, k013, k012 = qdefects
    return k123 - k023 + k013 - k012


def evaluate_prime002_budget(
    accumulated_loss: object,
    budget: object,
    runner: str,
    authorizer: str,
) -> Outcome[Fraction]:
    """Algorithm Prime 002 continue-until-unauthorized evaluation."""
    if not isinstance(runner, str) or not runner.strip():
        raise TypeError("Runner identity must be a non-empty string")
    if not isinstance(authorizer, str) or not authorizer.strip():
        raise TypeError("Authorizer identity must be a non-empty string")
    if runner == authorizer:
        return Refused(
            code=RefusalCode.NO_RULE,
            message="Self-authorization refusal: runner and authorizer identities cannot coincide",
        )
    qloss = require_fraction(accumulated_loss, "accumulated_loss")
    qbudget = require_fraction(budget, "budget")
    if qloss <= qbudget:
        return Accepted(qloss)
    return Refused(
        code=RefusalCode.BUDGET_EXHAUSTED,
        message=f"Accumulated loss {qloss} exceeds authorization budget {qbudget}",
    )
