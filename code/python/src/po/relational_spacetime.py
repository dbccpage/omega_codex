"""Zero-container relational spacetime without metric coordinates, codimension-2 bones, and Regge holonomy.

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
)
from po.simplicial import Simplex, SimplicialComplex


@dataclass(frozen=True)
class RelationalSpacetimeComplex:
    """Discrete relational complex without ambient embedding or background coordinates."""

    complex: SimplicialComplex

    def codimension_2_bones(self) -> Tuple[Simplex, ...]:
        """Extract all codimension-2 hinges (bones) in the top-dimensional simplicial complex."""
        top_dim = self.complex.max_dim
        if top_dim < 2:
            return ()
        bone_dim = top_dim - 2
        return self.complex.simplices_of_dim(bone_dim)

    def bone_incident_simplices(self, bone: Simplex) -> Tuple[Simplex, ...]:
        """Find all top-dimensional simplices incident on a given codimension-2 bone."""
        top_simplices = self.complex.simplices_of_dim(self.complex.max_dim)
        bone_set = set(bone)
        return tuple(s for s in top_simplices if bone_set.issubset(set(s)))

    def evaluate_deficit_holonomy(
        self,
        bone: Simplex,
        dihedral_angles: Dict[Simplex, object],
        total_cycle: object = 2,
    ) -> Fraction:
        """Compute exact rational deficit angle ε_h = total_cycle - sum_{σ ⊃ h} θ(σ, h)."""
        tot = require_fraction(total_cycle, "total_cycle")
        incident = self.bone_incident_simplices(bone)
        sum_angles = Fraction(0)
        for s in incident:
            if s in dihedral_angles:
                sum_angles += require_fraction(dihedral_angles[s], f"angle({s})")
        return tot - sum_angles

    def projection_friction(
        self,
        cochain: Sequence[object],
        weights: Optional[Sequence[object]] = None,
    ) -> Outcome[Fraction]:
        """Compute projection friction as the minimal distance to exact 0-coboundaries.

        Returns:
            Accepted(Fraction): on successful primal-dual solution, wrapping primal_value.
            Refused: on dimension mismatch, invalid input, or solver refusal.
        """
        from po.dual_certifier import solve_projection_obstruction

        d0 = self.complex.coboundary_matrix(0)
        res = solve_projection_obstruction(d0, cochain, weights)
        if res.is_ok:
            return Accepted(res.value.primal_value)
        return Refused(code=res.code, message=res.message)
