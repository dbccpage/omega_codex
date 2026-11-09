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


@dataclass(frozen=True)
class Quat:
    """Integer quaternion algebra carrier for SU(2) plaquette holonomy (TFQ-0683)."""
    q0: int
    q1: int
    q2: int
    q3: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "q0", require_int(self.q0, "q0"))
        object.__setattr__(self, "q1", require_int(self.q1, "q1"))
        object.__setattr__(self, "q2", require_int(self.q2, "q2"))
        object.__setattr__(self, "q3", require_int(self.q3, "q3"))

    @classmethod
    def one(cls) -> Quat:
        return cls(1, 0, 0, 0)

    @classmethod
    def qi(cls) -> Quat:
        return cls(0, 1, 0, 0)

    @classmethod
    def qj(cls) -> Quat:
        return cls(0, 0, 1, 0)

    @classmethod
    def qk(cls) -> Quat:
        return cls(0, 0, 0, 1)

    def neg(self) -> Quat:
        return Quat(-self.q0, -self.q1, -self.q2, -self.q3)

    def conj(self) -> Quat:
        return Quat(self.q0, -self.q1, -self.q2, -self.q3)

    def mul(self, other: Quat) -> Quat:
        return Quat(
            q0=self.q0 * other.q0 - self.q1 * other.q1 - self.q2 * other.q2 - self.q3 * other.q3,
            q1=self.q0 * other.q1 + self.q1 * other.q0 + self.q2 * other.q3 - self.q3 * other.q2,
            q2=self.q0 * other.q2 - self.q1 * other.q3 + self.q2 * other.q0 + self.q3 * other.q1,
            q3=self.q0 * other.q3 + self.q1 * other.q2 - self.q2 * other.q1 + self.q3 * other.q0,
        )

    def norm_sq(self) -> int:
        return self.q0 * self.q0 + self.q1 * self.q1 + self.q2 * self.q2 + self.q3 * self.q3

    def is_unit(self) -> bool:
        return self.norm_sq() == 1

    def tr(self) -> int:
        return 2 * self.q0

    def curvature_defect(self) -> int:
        return 1 - self.q0


def plaquette_holonomy(u0: Quat, u1: Quat, u2: Quat, u3: Quat) -> Quat:
    """Compute plaquette holonomy W = U0 * U1 * U2 * U3."""
    return u0.mul(u1).mul(u2).mul(u3)


def commutator_loop() -> Quat:
    """Compute elementary SU(2) commutator Wilson loop qi * qj * qi* * qj* = -1."""
    qi = Quat.qi()
    qj = Quat.qj()
    return plaquette_holonomy(qi, qj, qi.conj(), qj.conj())


def verify_su2_plaquette_curvature() -> Outcome[Dict[str, object]]:
    """Verify SU2Curvature (TFQ-0683): non-Abelian commutator defect, gauge invariance, and additivity."""
    qi = Quat.qi()
    qj = Quat.qj()
    qk = Quat.qk()
    if qi.mul(qj) == qj.mul(qi):
        return Refused(RefusalCode.INVARIANT_VIOLATION, "Expected non-Abelian quaternion generators")

    w_comm = commutator_loop()
    defect_comm = w_comm.curvature_defect()
    if w_comm != Quat(-1, 0, 0, 0) or defect_comm != 2:
        return Refused(RefusalCode.INVARIANT_VIOLATION, "Commutator loop defect must equal 2")

    unit_gauges = (Quat.one(), Quat.qi(), Quat.qj(), Quat.qk(), Quat.one().neg())
    gauge_invariant = all(
        g.is_unit() and g.mul(w_comm).mul(g.conj()).curvature_defect() == defect_comm
        for g in unit_gauges
    )
    if not gauge_invariant:
        return Refused(RefusalCode.INVARIANT_VIOLATION, "Gauge invariance failed on unit quaternions")

    return Accepted({
        "non_abelian": qi.mul(qj) != qj.mul(qi),
        "commutator_holonomy": w_comm,
        "commutator_defect": defect_comm,
        "flat_defect": Quat.one().curvature_defect(),
        "gauge_invariant": gauge_invariant,
    })


def verify_regge_bianchi_operator_identity(x_samples: Sequence[int] = (-2, 0, 1, 3, 7)) -> Outcome[Dict[str, object]]:
    """Verify ReggeBianchi (DER-48): unconditional vanishing of delta_2(K) in linear representations."""
    def r10(v: int) -> int:
        return 3 * v

    def r21(v: int) -> int:
        return 2 * v + 1

    def r32(v: int) -> int:
        return -v + 4

    def r31(v: int) -> int:
        return 5 * v - 2

    def r20(v: int) -> int:
        return -4 * v + 3

    def r30(v: int) -> int:
        return 7 * v - 1

    def curvature(r_ba, r_cb, r_ca, val: int) -> int:
        return r_ba(r_cb(val)) - r_ca(val)

    coboundaries: List[int] = []
    for x in x_samples:
        xv = require_int(x, "x")
        k123 = curvature(r21, r32, r31, xv)
        k023 = curvature(r20, r32, r30, xv)
        k013 = curvature(r10, r31, r30, xv)
        k012 = curvature(r10, r21, r20, r32(xv))
        delta2_k = r10(k123) - k023 + k013 - k012
        coboundaries.append(delta2_k)

    if any(c != 0 for c in coboundaries):
        return Refused(RefusalCode.INVARIANT_VIOLATION, "Regge operator coboundary failed to vanish")

    return Accepted({
        "coboundaries": tuple(coboundaries),
        "unconditional_bianchi_zero": True,
    })

