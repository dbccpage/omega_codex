"""q_F transport-cone obstruction -- finite shadow (spine §4 L132, §5 L145).

Cone(f)^n = C_A^{n+1} (+) C_B^n,  d_Cone(a,b) = (-d_A a, f(a) - d_B b).
Q_F^1 = Cone^1 / im(d0^F);  q_F = 0 <=> repair certificate alpha exists.

Two exact instances:

* minimal Q_F^1 ~= Q witness: dim 1, q_F != 0  (the genuine local-global gap).
  This is the smallest instance hitting the spine invariant Q_F^1 ~= R; it is
  NOT the literal two-arrow parallel pair (which the spine does not pin down).
* coboundary instance: q_F = 0, witness alpha returned.
"""

from fractions import Fraction

from omega_homology.qmatrix import QMatrix
from omega_higher_category_theory.transport_cone import (
    TransportCone,
    TransportObstruction,
    q_F,
)
from omega_types.refusal import Refusal


def _Z(r, c):
    return QMatrix.zero(r, c)


def _minimal_qf1_witness_cone():
    """Minimal Q_F^1 ~= Q witness (zero-source cone). C_A = 0 ; C_B = (0,1,0).

    Cone^0 = A1+B0 = 0,  Cone^1 = A2+B1 = 1,  Cone^2 = A3+B2 = 0.
    d0_F : 0 -> Q^1 is the zero map => im(d0_F) = 0 => Q_F^1 = Q^1 ~= Q (dim 1).

    NB: this is the smallest instance hitting the spine invariant Q_F^1 ~= R
    (=> R here) with q_F != 0; it is NOT the literal two-arrow parallel pair
    (f, g : A => B). The spine fixes only Q_F^1 ~= R, not a concrete C_A,C_B,f,
    so this faithful minimal witness stands in; the literal parallel-pair and
    the general CODA-MUR cone over arbitrary certified transport remain roadmap.
    """
    ca_dims = [0, 0, 0, 0]
    cb_dims = [0, 1, 0]
    d_a = [_Z(0, 0), _Z(0, 0), _Z(0, 0)]  # d_A^0, d_A^1, d_A^2
    d_b = [_Z(1, 0), _Z(0, 1)]  # d_B^0: 0->1, d_B^1: 1->0
    f = [_Z(0, 0), _Z(1, 0), _Z(0, 0)]  # f^0,f^1,f^2
    return TransportCone.from_transport(ca_dims, cb_dims, d_a, d_b, f)


def test_minimal_witness_qf1_is_one_dimensional_and_qf_nonzero():
    cone = _minimal_qf1_witness_cone()
    assert isinstance(cone, TransportCone)
    assert cone.cone1_dim == 1
    res = q_F(cone, [1])
    assert isinstance(res, TransportObstruction)
    # Q_F^1 ~= Q  (the spine's Q_F^1 ~= R finite shadow).
    assert res.qf1_dim == 1
    # defect [1] is not in im(d0_F) (which is 0) => q_F != 0.
    assert res.q_F_zero is False
    assert res.alpha is None
    assert res.is_auth is False


def _coboundary_cone():
    """An instance where the defect IS a coboundary, so q_F = 0.

    C_A = (A0=0,A1=1,A2=0,A3=0) ; C_B = (B0=1,B1=1,B2=0), f^1 = [1].
    Cone^0 = A1+B0 = 2,  Cone^1 = A2+B1 = 1.
    d0_F : Q^2 -> Q^1 = [ f^1 | -d_B^0 ].  With f^1=[1], d_B^0=[0]:
        d0_F = [ 1  0 ]  (surjective) => im = Q^1 => any defect is a coboundary.
    """
    ca_dims = [0, 1, 0, 0]
    cb_dims = [1, 1, 0]
    d_a = [_Z(1, 0), _Z(0, 1), _Z(0, 0)]  # d_A^0:0->1, d_A^1:1->0, d_A^2
    d_b = [_Z(1, 1), _Z(0, 1)]  # d_B^0:1->1 (=[0]), d_B^1:1->0
    f = [_Z(1, 0), QMatrix.from_row_major(1, 1, [1]), _Z(0, 0)]
    return TransportCone.from_transport(ca_dims, cb_dims, d_a, d_b, f)


def test_coboundary_case_qf_zero_yields_repair_witness():
    cone = _coboundary_cone()
    assert isinstance(cone, TransportCone)
    assert cone.cone1_dim == 1
    res = q_F(cone, [3])
    assert isinstance(res, TransportObstruction)
    # d0_F surjective => Q_F^1 = 0 (dim 0) => every defect glues.
    assert res.qf1_dim == 0
    assert res.q_F_zero is True
    # witness alpha satisfies d0_F alpha = defect  (the GTMUR-T07 certificate).
    alpha = res.alpha
    assert alpha is not None
    acol = QMatrix(cone.cone0_dim, 1, [[a] for a in alpha])
    reproduced = [r[0] for r in cone.d0_F.matmul(acol).data]
    assert reproduced == [Fraction(3)]


def test_cone_is_a_complex_d2_zero_validated():
    # Both constructed cones satisfy d1_F . d0_F = 0 (else from_transport refuses).
    for cone in (_minimal_qf1_witness_cone(), _coboundary_cone()):
        assert isinstance(cone, TransportCone)
        if cone.cone2_dim > 0:
            assert cone.d1_F.matmul(cone.d0_F).is_zero()


def test_defect_dimension_mismatch_refuses():
    cone = _minimal_qf1_witness_cone()
    res = q_F(cone, [1, 2])  # Cone^1 dim is 1
    assert isinstance(res, Refusal)
    assert res.reason == "TransportObstructionMalformed"


def test_bad_cone_d2_nonzero_is_refused():
    # Force d1_F . d0_F != 0 by an inconsistent f vs d_B so the cone law breaks.
    # C_A=(0,1,1,0), C_B=(1,1,1): make f a chain map failure.
    ca_dims = [0, 1, 1, 0]
    cb_dims = [1, 1, 1]
    d_a = [
        _Z(1, 0),
        QMatrix.from_row_major(1, 1, [1]),  # d_A^1: A1->A2 = [1]
        _Z(0, 1),
    ]  # d_A^2: A2->A3
    d_b = [
        QMatrix.from_row_major(1, 1, [0]),  # d_B^0: B0->B1
        QMatrix.from_row_major(1, 1, [1]),
    ]  # d_B^1: B1->B2 = [1]
    # f not a chain map: f^2 d_A^1 != d_B^1 f^1  -> cone d^2 != 0.
    f = [
        _Z(1, 0),
        QMatrix.from_row_major(1, 1, [1]),  # f^1
        QMatrix.from_row_major(1, 1, [5]),
    ]  # f^2 (wrong)
    res = TransportCone.from_transport(ca_dims, cb_dims, d_a, d_b, f)
    assert isinstance(res, Refusal)
    assert res.reason == "CochainTransportRefusal"
