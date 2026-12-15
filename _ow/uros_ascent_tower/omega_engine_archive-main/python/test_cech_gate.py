"""CODA-FOC-CHECK-01 Cech contextual-obstruction gate (spine §2.1, L103-119).

Finite shadow: the 3-arc cover of a circle. 3 patches, 3 pairwise overlaps,
empty triple overlap (C^2 = 0), constant sheaf Q, simplicial +-1 coboundary.
Then H^1(U, Q) ~= Q, so ContextualObstruction is genuinely reachable.

    delta0 : C^0 -> C^1,  (delta0 t)_{ij} = t_j - t_i, edges {0->1, 1->2, 2->0}:
        [ -1  1  0 ]
        [  0 -1  1 ]
        [  1  0 -1 ]   rank 2, im = {z : sum(z) = 0}

    delta1 = 0 (C^2 = 0): every 1-cochain is a cocycle.
"""

from fractions import Fraction


from omega_homology.qmatrix import QMatrix
from omega_sheaf_theory.cech_gate import (
    LocalSection,
    CechConsistent,
    cech_gate,
)
from omega_types.refusal import Refusal


def _delta0() -> QMatrix:
    return QMatrix.from_row_major(3, 3, [-1, 1, 0, 0, -1, 1, 1, 0, -1])


def _delta1() -> QMatrix:
    # C^2 = 0: delta1 : C^1(3) -> C^2(0)
    return QMatrix.zero(0, 3)


def _sections(values=None):
    if values is None:
        values = [[Fraction(0)], [Fraction(0)], [Fraction(0)]]
    return [LocalSection(patch=i, value=values[i], valid=True) for i in range(3)]


def test_contextual_obstruction_on_nonzero_class():
    # z = [1,1,1], sum = 3 != 0  => not a coboundary => nonzero Cech class.
    res = cech_gate(_sections(), _delta0(), _delta1(), [1, 1, 1])
    assert isinstance(res, Refusal)
    assert res.reason == "ContextualObstruction"
    assert res.details["klass"] == "nonzero"
    # FIREWALL: no positive-Phi_1-mass claim is asserted (spine L116-118).
    assert res.details["phi1_mass_claim"] is None


def test_consistent_on_nonzero_coboundary():
    # GENUINE gluing: constant-sheaf sections s = [0, 1, 3] have overlap
    # discrepancy delta0 s = [s1-s0, s2-s1, s0-s2] = [1, 2, -3]. We feed that
    # exact discrepancy as z, so z IS delta0 s and the glued section is real.
    secs = _sections([[Fraction(0)], [Fraction(1)], [Fraction(3)]])
    res = cech_gate(secs, _delta0(), _delta1(), [1, 2, -3])
    assert isinstance(res, CechConsistent)
    assert res.klass == "zero"
    assert res.is_auth is False
    # witness t reproduces z under delta0: delta0 t == z.
    t = res.witness_t
    d0 = _delta0()
    tcol = QMatrix(3, 1, [[ti] for ti in t])
    reproduced = [r[0] for r in d0.matmul(tcol).data]
    assert reproduced == [Fraction(1), Fraction(2), Fraction(-3)]
    # The glued global section s_i - t_i is genuinely GLOBAL: constant across
    # patches (a real section of the constant sheaf). This is the faithful check
    # that gluing succeeded -- not merely that three vectors were returned.
    glued = [g[0] for g in res.glued_global]
    assert glued[0] == glued[1] == glued[2]


def test_consistent_is_a_nonzero_cochain_not_trivial_z():
    # Discriminator guard: the consistent case must use a nonzero coboundary,
    # not z = 0 (which would not exercise the membership test).
    z = [1, 2, -3]
    assert any(v != 0 for v in z)
    secs = _sections([[Fraction(0)], [Fraction(1)], [Fraction(3)]])
    res = cech_gate(secs, _delta0(), _delta1(), z)
    assert isinstance(res, CechConsistent)


def test_local_invalid_when_a_section_missing():
    secs = _sections()
    secs[1] = LocalSection(patch=1, value=None, valid=False)
    res = cech_gate(secs, _delta0(), _delta1(), [0, 0, 0])
    assert isinstance(res, Refusal)
    assert res.reason == "LocalInvalid"
    assert res.details["patch"] == 1


def test_local_invalid_fires_before_cohomology():
    # Even with a nonzero-class z, a missing section short-circuits to LocalInvalid.
    secs = _sections()
    secs[0] = LocalSection(patch=0, value=None, valid=False)
    res = cech_gate(secs, _delta0(), _delta1(), [1, 1, 1])
    assert isinstance(res, Refusal)
    assert res.reason == "LocalInvalid"


def test_non_cocycle_is_malformed_not_a_terminal():
    # Use a cover with a nontrivial delta1 so a non-cocycle is detectable.
    # 3 patches in a chain 0-1-2 with a single triple face making delta1 != 0.
    delta0 = QMatrix.from_row_major(2, 3, [-1, 1, 0, 0, -1, 1])  # edges 01, 12
    delta1 = QMatrix.from_row_major(1, 2, [1, 1])  # face: e01 + e12
    secs = [LocalSection(patch=i, value=[Fraction(0)], valid=True) for i in range(3)]
    # z with delta1 z = z01 + z12 = 3 != 0 -> not a cocycle.
    res = cech_gate(secs, delta0, delta1, [1, 2])
    assert isinstance(res, Refusal)
    assert res.reason == "CechGateMalformed"


def test_dimension_mismatch_is_malformed():
    res = cech_gate(_sections(), _delta0(), _delta1(), [1, 1])  # wrong length
    assert isinstance(res, Refusal)
    assert res.reason == "CechGateMalformed"
