"""Computational kernel for {{PAPER_TITLE}}.

Exact rational arithmetic and discrete obstruction functional evaluation.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class CochainComplex:
    dim: int
    edges: Sequence[tuple[int, int]]

    def coboundary_0(self, v_vals: Sequence[Fraction]) -> list[Fraction]:
        """Compute d0 on vertex cochain."""
        res: list[Fraction] = []
        for src, dst in self.edges:
            res.append(v_vals[dst] - v_vals[src])
        return res

    def evaluate_phi1(self, edge_vals: Sequence[Fraction]) -> Fraction:
        """Pointwise evaluation of residual cochain mass."""
        return sum(abs(x) for x in edge_vals)


def example_cyclic_complex() -> CochainComplex:
    """Return a standard 3-cycle complex."""
    return CochainComplex(dim=1, edges=((0, 1), (1, 2), (2, 0)))
