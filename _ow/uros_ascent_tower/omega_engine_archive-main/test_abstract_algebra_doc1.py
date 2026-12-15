"""Narrow doc-conformance tests for the patched omega_abstract_algebra package.

Covers (from the doc-1 review priority list):
  * zero obstruction (phi1 LP-float diagnostic ~ 0)
  * nonzero obstruction (phi1 LP-float diagnostic ~ ||x||_1)
  * bad d1 o d0 shape -> CochainShapeViolation refusal (no raw ValueError)
  * bad matrix shape -> ValueError at construction
"""

import pytest

from omega_abstract_algebra import (
    FiniteVectorSpace,
    MatrixMap,
    CochainComplex,
    compute_phi1_lp_float,
    compute_phi1_exact,
)
from omega_types.refusal import Refusal


def _cochain(d0_matrix, d1_matrix=None):
    """Build a well-formed C0 --d0--> C1 --d1--> C2 complex.

    C0 = {a}, C1 = {p}, C2 = {z}. d0/d1 entries must be valid against their
    own declared spaces.
    """
    C0 = FiniteVectorSpace(["a"])
    C1 = FiniteVectorSpace(["p"])
    C2 = FiniteVectorSpace(["z"])
    d0 = MatrixMap(C0, C1, d0_matrix)
    d1 = MatrixMap(C1, C2, d1_matrix or {})
    return CochainComplex(C0, C1, C2, d0, d1)


def test_alias_points_to_lp_float():
    assert compute_phi1_exact is compute_phi1_lp_float


def test_zero_obstruction():
    # x = d0(a) = 1*p lies exactly in im(d0); obstruction mass ~ 0.
    cochain = _cochain({("p", "a"): 1.0})
    x = cochain.C1.make_vector({"p": 1.0})
    witness = compute_phi1_lp_float(cochain, x)
    assert not isinstance(witness, Refusal)
    assert witness.primal.mass < 1e-7


def test_nonzero_obstruction():
    # d0 is the zero map, so im(d0) = {0}; mass == ||x||_1 = 3.0.
    cochain = _cochain({})
    x = cochain.C1.make_vector({"p": 3.0})
    witness = compute_phi1_lp_float(cochain, x)
    assert not isinstance(witness, Refusal)
    assert witness.primal.mass == pytest.approx(3.0, abs=1e-7)


def test_bad_d1_d0_shape_refuses():
    # d1's declared domain basis is {X}, which does NOT match d0's codomain
    # basis {p}. The matrix entry ("z", "X") is valid against d1's own spaces,
    # so construction succeeds, but compose() is ill-defined.
    C0 = FiniteVectorSpace(["a"])
    C1 = FiniteVectorSpace(["p"])
    C1_bad = FiniteVectorSpace(["X"])
    C2 = FiniteVectorSpace(["z"])
    d0 = MatrixMap(C0, C1, {("p", "a"): 1.0})
    d1 = MatrixMap(C1_bad, C2, {("z", "X"): 1.0})
    cochain = CochainComplex(C0, C1, C2, d0, d1)

    result = cochain.check_d1_d0_zero()
    assert isinstance(result, Refusal)
    assert result.reason == "CochainShapeViolation"


def test_bad_matrix_shape_raises():
    domain = FiniteVectorSpace(["a"])
    codomain = FiniteVectorSpace(["p"])
    # "FOREIGN" is not in the domain basis -> ValueError at construction.
    with pytest.raises(ValueError):
        MatrixMap(domain, codomain, {("p", "FOREIGN"): 1.0})
