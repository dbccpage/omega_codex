"""Verification suite for float-free BasicMatrix, GaussianRational, and DensityMatrix.

Covers parity with code/rust/src/linear_algebra/src/backend/basic_matrix.rs,
code/rust/src/linear_algebra/src/exact_field/{involution,ordered}.rs, and
code/rust/src/linear_algebra/src/linear_algebra/density.rs.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from gr_l1.domain.presheaf import (
    BasicMatrix,
    CausalEvent,
    DensityMatrix,
    DensityMatrixCandidate,
    DensityMatrixValidationReport,
    GaussianRational,
    OperationLimits,
    adjoint,
    entrywise_l1_distance,
    hermitian_form,
    hermitian_ldl,
    hermitian_violation,
    hilbert_schmidt_distance_sq,
    hs_inner,
    outer_product,
    schatten1_distance,
    trace_gaussian,
    try_partial_trace,
    try_schatten1_distance,
)


def _gi(re: int, im: int = 0) -> GaussianRational:
    return GaussianRational.new(re, im)


def _gmat(rows: list[list[tuple[int, int]]]) -> BasicMatrix[GaussianRational]:
    res = BasicMatrix.from_rows([[_gi(re, im) for re, im in row] for row in rows])
    assert res.is_ok()
    return res.value


def test_presheaf_package_contains_zero_float_or_numpy_imports_and_literals() -> None:
    """Enforce zero float/complex literals and zero numpy/cmath imports in domain/presheaf."""
    presheaf_dir = Path(__file__).resolve().parents[2] / "src" / "gr_l1" / "domain" / "presheaf"
    py_files = sorted(presheaf_dir.glob("*.py"))
    assert {p.name for p in py_files} >= {
        "__init__.py",
        "basic_matrix.py",
        "causal_set.py",
        "decoherence.py",
        "density.py",
        "density_matrix.py",
        "quantum_presheaf.py",
    }
    forbidden_imports = {"numpy", "cmath", "scipy"}
    for path in py_files:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                pytest.fail(f"Float/complex literal {node.value!r} found in {path.name}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    assert root not in forbidden_imports, f"{root} imported in {path.name}"
            if isinstance(node, ast.ImportFrom) and node.module is not None:
                root = node.module.split(".")[0]
                assert root not in forbidden_imports, f"{root} imported in {path.name}"


def test_float_complex_and_bool_are_refused_across_all_exact_boundaries() -> None:
    """Refuse float, complex, numpy scalars, and bool across scalars, matrices, and states."""
    bad_floats: tuple[object, ...] = (
        0.0,
        0.5,
        1.0 + 0.0j,
        float("nan"),
        float("inf"),
        -float("inf"),
        1e308,
        np.float64(0.5),
        np.complex128(1.0 + 0.0j),
    )
    for bad in bad_floats:
        g_res = GaussianRational.try_from(bad)
        assert g_res.is_err() and g_res.error.code == "FLOAT_FORBIDDEN"
        with pytest.raises(TypeError, match="FLOAT_FORBIDDEN"):
            GaussianRational(bad, Fraction(0, 1))  # type: ignore[arg-type]
        m_res = BasicMatrix.from_row_major(1, 1, [bad])
        assert m_res.is_err() and m_res.error.code == "FLOAT_FORBIDDEN"
        with pytest.raises(TypeError, match="FLOAT_FORBIDDEN"):
            BasicMatrix(1, 1, (bad,))
        d_res = DensityMatrix.try_from_raw(1, [bad])
        assert d_res.is_err() and d_res.error.code == "FLOAT_FORBIDDEN"
        with pytest.raises(TypeError, match="FLOAT_FORBIDDEN"):
            CausalEvent(0, (bad,))  # type: ignore[arg-type]

    for bad_bool in (True, False):
        b_res = GaussianRational.try_from(bad_bool)
        assert b_res.is_err() and b_res.error.code == "INVALID_SCALAR"
        mb_res = BasicMatrix.from_row_major(1, 1, [bad_bool])
        assert mb_res.is_err() and mb_res.error.code == "INVALID_SCALAR"
        with pytest.raises(TypeError, match="INVALID_DIMENSION"):
            BasicMatrix(True, 1, (1,))


def test_basic_matrix_algebra_transpose_and_operation_limits() -> None:
    """Verify BasicMatrix row-major algebra, transpose, mul_vec, and explicit budgets."""
    a_res = BasicMatrix.from_rows(
        [[Fraction(1), Fraction(2), Fraction(3)], [Fraction(4), Fraction(5), Fraction(6)]]
    )
    b_res = BasicMatrix.from_rows(
        [[Fraction(7), Fraction(8)], [Fraction(9), Fraction(10)], [Fraction(11), Fraction(12)]]
    )
    assert a_res.is_ok() and b_res.is_ok()
    a_mat, b_mat = a_res.value, b_res.value

    prod_res = a_mat.mul(b_mat, Fraction(0))
    assert prod_res.is_ok()
    expected = BasicMatrix.from_rows(
        [[Fraction(58), Fraction(64)], [Fraction(139), Fraction(154)]]
    ).value
    assert prod_res.value == expected

    tr_res = a_mat.try_transpose()
    assert tr_res.is_ok()
    assert tr_res.value.shape() == (3, 2)
    assert tr_res.value.entry(2, 1) == Fraction(6)

    mv_res = a_mat.mul_vec((Fraction(1), Fraction(0), Fraction(-1)), Fraction(0))
    assert mv_res.is_ok()
    assert mv_res.value == (Fraction(-2), Fraction(-2))

    # Budget boundary: 2x2 * 2x2 uses 4 output elements and 4 * 2 * 2 = 16 scalar ops
    m2 = BasicMatrix.identity(2, Fraction(0), Fraction(1)).value
    assert m2.checked_mul_with_limits(m2, Fraction(0), OperationLimits(4, 16)).is_ok()
    op_err = m2.checked_mul_with_limits(m2, Fraction(0), OperationLimits(4, 15))
    assert op_err.is_err() and op_err.error.code == "OPERATION_LIMIT_EXCEEDED"
    alloc_err = m2.checked_mul_with_limits(m2, Fraction(0), OperationLimits(3, 16))
    assert alloc_err.is_err() and alloc_err.error.code == "ALLOCATION_LIMIT_EXCEEDED"

    ragged = BasicMatrix.from_rows([[1, 2], [3]])
    assert ragged.is_err() and ragged.error.code == "SHAPE_MISMATCH"
    oob = m2.get(2, 0)
    assert oob.is_err() and oob.error.code == "INDEX_OUT_OF_BOUNDS"


def test_gaussian_rational_pauli_algebra_and_hermitian_ldl_witnesses() -> None:
    """Verify Q(i) involution, Pauli algebra, LDL* reconstruction, and negative witnesses."""
    pauli_x = _gmat([[(0, 0), (1, 0)], [(1, 0), (0, 0)]])
    pauli_y = _gmat([[(0, 0), (0, -1)], [(0, 1), (0, 0)]])
    pauli_z = _gmat([[(1, 0), (0, 0)], [(0, 0), (-1, 0)]])
    eye2 = BasicMatrix.identity(2, GaussianRational.zero(), GaussianRational.one()).value

    for p_mat in (pauli_x, pauli_y, pauli_z):
        assert hermitian_violation(p_mat).value is None
        assert adjoint(p_mat).value == p_mat
        assert p_mat.mul(p_mat, GaussianRational.zero()).value == eye2
        assert trace_gaussian(p_mat).value == GaussianRational.zero()

    # XY == iZ
    xy = pauli_x.mul(pauli_y, GaussianRational.zero()).value
    iz = pauli_z.map(lambda z: GaussianRational.imag_unit() * z).value
    assert xy == iz

    # Strictly positive definite Hermitian matrix over Q(i): [[2, 1 - i], [1 + i, 3]]
    pos_herm = _gmat([[(2, 0), (1, -1)], [(1, 1), (3, 0)]])
    ldl_pos = hermitian_ldl(pos_herm)
    assert ldl_pos.is_ok()
    assert ldl_pos.value.is_positive_semidefinite() is True
    assert ldl_pos.value.pivots == (Fraction(2, 1), Fraction(2, 1))
    assert ldl_pos.value.reconstruct().value == pos_herm

    # Zero-pivot-with-nonzero-column indefinite Hermitian matrix: Pauli Y
    ldl_y = hermitian_ldl(pauli_y)
    assert ldl_y.is_ok()
    assert ldl_y.value.is_positive_semidefinite() is False
    assert ldl_y.value.outcome_kind == "ZERO_PIVOT_WITH_NONZERO_COLUMN"
    form_y = hermitian_form(pauli_y, ldl_y.value.witness)
    assert form_y.is_ok() and form_y.value == _gi(-1, 0)

    # Negative-pivot indefinite Hermitian matrix: [[1, 2], [2, 1]] -> pivots (1, -3)
    indef = _gmat([[(1, 0), (2, 0)], [(2, 0), (1, 0)]])
    ldl_indef = hermitian_ldl(indef)
    assert ldl_indef.is_ok()
    assert ldl_indef.value.is_positive_semidefinite() is False
    assert ldl_indef.value.outcome_kind == "NEGATIVE_PIVOT"
    form_indef = hermitian_form(indef, ldl_indef.value.witness)
    assert form_indef.is_ok() and form_indef.value.re == Fraction(-3, 1)


def test_density_matrix_validation_forgery_protection_partial_traces_and_mixture() -> None:
    """Verify separate DensityMatrixCandidate vs DensityMatrix, partial traces, and mixtures."""
    # Complex pure state |psi> = (3/5)|0> + (4i/5)|1> in Q(i)^2
    psi = (GaussianRational.new(Fraction(3, 5), 0), GaussianRational.new(0, Fraction(4, 5)))
    rho_pure = DensityMatrix.from_amplitudes(psi)
    assert rho_pure.is_pure() is True
    assert rho_pure.trace() == Fraction(1, 1)
    assert rho_pure.purity() == Fraction(1, 1)
    assert rho_pure.entry(0, 1) == GaussianRational.new(0, Fraction(-12, 25))
    assert rho_pure.entry(1, 0) == GaussianRational.new(0, Fraction(12, 25))

    # Direct constructor forgery attempt with fake report must fail closed
    bad_mat = _gmat([[(2, 0), (0, 0)], [(0, 0), (-1, 0)]])
    forged_report = DensityMatrixValidationReport(
        trace=Fraction(1, 1),
        purity=Fraction(5, 1),
        ldlt_pivots=(Fraction(2, 1), Fraction(0, 1)),
    )
    with pytest.raises(ValueError, match="INVALID_DENSITY_MATRIX"):
        DensityMatrix(matrix=bad_mat, validation=forged_report)
    with pytest.raises(ValueError, match="INVALID_DENSITY_MATRIX"):
        replace(rho_pure, matrix=bad_mat)
    non_herm_cand = DensityMatrixCandidate.from_raw(2, (1, 1, 0, 0))
    assert non_herm_cand.is_hermitian() is False
    assert non_herm_cand.validate().error.code == "INVALID_DENSITY_MATRIX"

    # Exact Bell-type entangled state: (3/5)|00> + (4/5)|11> on H_A(2) tensor H_B(2)
    entangled = DensityMatrix.from_amplitudes(
        (Fraction(3, 5), Fraction(0, 1), Fraction(0, 1), Fraction(4, 5))
    )
    expected_reduced = DensityMatrix.from_diagonal_probs((Fraction(9, 25), Fraction(16, 25)))
    red_a = entangled.partial_trace_b(2, 2)
    red_b = entangled.partial_trace_a(2, 2)
    assert red_a.is_ok() and red_b.is_ok()
    assert red_a.value == expected_reduced
    assert red_b.value == expected_reduced
    assert try_partial_trace(entangled, keep_dim=2).value == expected_reduced

    # Convex mixture and exact distance checks (including irrational singular-value refusal)
    mixed2 = DensityMatrix.maximally_mixed(2)
    blend = rho_pure.try_mixture(Fraction(1, 3), mixed2)
    assert blend.is_ok()
    assert blend.value.trace() == Fraction(1, 1)
    assert Fraction(1, 2) < blend.value.purity() < Fraction(1, 1)
    assert rho_pure.try_mixture(Fraction(3, 2), mixed2).error.code == "INVALID_WEIGHT"

    # Plus state |+><+| = [[1/2, 1/2], [1/2, 1/2]] vs |0><0| has eigenvalues +-1/sqrt(2)
    plus_state = DensityMatrix.from_raw(
        2, (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
    )
    ket0 = DensityMatrix.pure_state((1, 0))
    assert hilbert_schmidt_distance_sq(plus_state, ket0) == Fraction(1, 2)
    assert entrywise_l1_distance(plus_state, ket0) == Fraction(2, 1)
    irrat_s1 = try_schatten1_distance(plus_state, ket0)
    assert irrat_s1.is_err() and irrat_s1.is_refusal()
    assert irrat_s1.error.code == "IRRATIONAL_SPECTRUM"

    # Rank-2 orthogonal states in d=3 have rational Schatten-1 distance == 1
    ket0_d3 = DensityMatrix.pure_state((1, 0, 0))
    ket2_d3 = DensityMatrix.pure_state((0, 0, 1))
    assert hs_inner(ket0_d3.matrix, ket2_d3.matrix).value == GaussianRational.zero()
    assert schatten1_distance(ket0_d3, ket2_d3) == Fraction(1, 1)
    assert outer_product((_gi(1, 0),), (_gi(1, 0),)).is_ok()
