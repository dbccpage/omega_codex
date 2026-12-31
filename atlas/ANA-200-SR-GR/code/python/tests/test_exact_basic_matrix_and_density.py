"""Verification suite for float-free BasicMatrix, GaussianRational, and DensityMatrix.

Covers parity with code/rust/src/linear_algebra/src/backend/basic_matrix.rs,
code/rust/src/linear_algebra/src/exact_field/{involution,ordered}.rs, and
code/rust/src/linear_algebra/src/linear_algebra/density.rs, plus regressions for
PR #591 matrix/density review findings 1-4.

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
    CausalSet,
    CechCohomology,
    DecoherenceFunctional,
    DensityMatrix,
    DensityMatrixCandidate,
    DensityMatrixValidationReport,
    GaussianRational,
    OperationLimits,
    QuantumPresheaf,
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

    xy = pauli_x.mul(pauli_y, GaussianRational.zero()).value
    iz = pauli_z.map(lambda z: GaussianRational.imag_unit() * z).value
    assert xy == iz

    pos_herm = _gmat([[(2, 0), (1, -1)], [(1, 1), (3, 0)]])
    ldl_pos = hermitian_ldl(pos_herm)
    assert ldl_pos.is_ok()
    assert ldl_pos.value.is_positive_semidefinite() is True
    assert ldl_pos.value.pivots == (Fraction(2, 1), Fraction(2, 1))
    assert ldl_pos.value.reconstruct().value == pos_herm

    ldl_y = hermitian_ldl(pauli_y)
    assert ldl_y.is_ok()
    assert ldl_y.value.is_positive_semidefinite() is False
    assert ldl_y.value.outcome_kind == "ZERO_PIVOT_WITH_NONZERO_COLUMN"
    form_y = hermitian_form(pauli_y, ldl_y.value.witness)
    assert form_y.is_ok() and form_y.value == _gi(-1, 0)

    indef = _gmat([[(1, 0), (2, 0)], [(2, 0), (1, 0)]])
    ldl_indef = hermitian_ldl(indef)
    assert ldl_indef.is_ok()
    assert ldl_indef.value.is_positive_semidefinite() is False
    assert ldl_indef.value.outcome_kind == "NEGATIVE_PIVOT"
    form_indef = hermitian_form(indef, ldl_indef.value.witness)
    assert form_indef.is_ok() and form_indef.value.re == Fraction(-3, 1)


def test_density_matrix_validation_forgery_protection_partial_traces_and_mixture() -> None:
    """Verify separate DensityMatrixCandidate vs DensityMatrix, partial traces, and mixtures."""
    psi = (GaussianRational.new(Fraction(3, 5), 0), GaussianRational.new(0, Fraction(4, 5)))
    rho_pure = DensityMatrix.from_amplitudes(psi)
    assert rho_pure.is_pure() is True
    assert rho_pure.trace() == Fraction(1, 1)
    assert rho_pure.purity() == Fraction(1, 1)
    assert rho_pure.entry(0, 1) == GaussianRational.new(0, Fraction(-12, 25))
    assert rho_pure.entry(1, 0) == GaussianRational.new(0, Fraction(12, 25))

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

    mixed2 = DensityMatrix.maximally_mixed(2)
    blend = rho_pure.try_mixture(Fraction(1, 3), mixed2)
    assert blend.is_ok()
    assert blend.value.trace() == Fraction(1, 1)
    assert Fraction(1, 2) < blend.value.purity() < Fraction(1, 1)
    assert rho_pure.try_mixture(Fraction(3, 2), mixed2).error.code == "INVALID_WEIGHT"

    plus_state = DensityMatrix.from_raw(
        2, (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
    )
    ket0 = DensityMatrix.pure_state((1, 0))
    assert hilbert_schmidt_distance_sq(plus_state, ket0) == Fraction(1, 2)
    assert entrywise_l1_distance(plus_state, ket0) == Fraction(2, 1)
    irrat_s1 = try_schatten1_distance(plus_state, ket0)
    assert irrat_s1.is_err() and irrat_s1.is_refusal()
    assert irrat_s1.error.code == "IRRATIONAL_SPECTRUM"

    ket0_d3 = DensityMatrix.pure_state((1, 0, 0))
    ket2_d3 = DensityMatrix.pure_state((0, 0, 1))
    assert hs_inner(ket0_d3.matrix, ket2_d3.matrix).value == GaussianRational.zero()
    assert schatten1_distance(ket0_d3, ket2_d3) == Fraction(1, 1)
    assert outer_product((_gi(1, 0),), (_gi(1, 0),)).is_ok()


def test_review_finding1_direct_constructor_freezes_mutable_sequence_storage() -> None:
    """Finding 1 [P2]: Mutating caller list after BasicMatrix(2, 2, entries) cannot alter rho."""
    entries = [
        GaussianRational.one(),
        GaussianRational.zero(),
        GaussianRational.zero(),
        GaussianRational.zero(),
    ]
    matrix = BasicMatrix(2, 2, entries)  # type: ignore[arg-type]
    rho = DensityMatrixCandidate(matrix).validate().value
    entries[0] = GaussianRational.new(-1)

    assert type(matrix.as_slice()) is tuple
    assert matrix.entry(0, 0) == GaussianRational.one()
    assert trace_gaussian(rho.matrix).value == GaussianRational.one()
    assert rho.trace() == Fraction(1, 1)
    assert hash(matrix) == hash(rho.matrix)

    e0 = CausalEvent(0)
    cs = CausalSet.from_relations((e0,), ())
    mutable_states = [(0, rho)]
    qp = QuantumPresheaf(cs, states=mutable_states)  # type: ignore[arg-type]
    mutable_states.clear()
    assert qp.get_state(e0) == rho

    eye2 = BasicMatrix.identity(2, GaussianRational.zero(), GaussianRational.one()).value
    op_eval = DecoherenceFunctional(qp, rho).evaluate_operators(eye2, eye2)
    assert op_eval.is_ok() and op_eval.value == GaussianRational.one()


def test_review_finding2_ldl_reconstruct_refuses_stopped_factorizations() -> None:
    """Finding 2 [P2]: reconstruct() refuses NEGATIVE_PIVOT and ZERO_PIVOT early stops."""
    neg_diag = _gmat([[(-1, 0), (0, 0)], [(0, 0), (1, 0)]])
    ldl_neg = hermitian_ldl(neg_diag).value
    assert ldl_neg.outcome_kind == "NEGATIVE_PIVOT"
    rec_neg = ldl_neg.reconstruct()
    assert rec_neg.is_err() and rec_neg.is_refusal()
    assert rec_neg.error.code == "INCOMPLETE_FACTORIZATION"

    pauli_x = _gmat([[(0, 0), (1, 0)], [(1, 0), (0, 0)]])
    ldl_zero = hermitian_ldl(pauli_x).value
    assert ldl_zero.outcome_kind == "ZERO_PIVOT_WITH_NONZERO_COLUMN"
    rec_zero = ldl_zero.reconstruct()
    assert rec_zero.is_err() and rec_zero.is_refusal()
    assert rec_zero.error.code == "INCOMPLETE_FACTORIZATION"


def test_review_finding3_block_involutive_and_general_rational_schatten1_spectra() -> None:
    """Finding 3 [P2]: 4x4 block +-I_2 states return exact 1; cubic non-rational is UNSUPPORTED."""
    q = Fraction(1, 4)
    z = Fraction(0, 1)
    rho_plus = DensityMatrix.from_raw(
        4,
        (
            q, z, q, z,
            z, q, z, q,
            q, z, q, z,
            z, q, z, q,
        ),
    )
    rho_minus = DensityMatrix.from_raw(
        4,
        (
            q, z, -q, z,
            z, q, z, -q,
            -q, z, q, z,
            z, -q, z, q,
        ),
    )
    s1_res = try_schatten1_distance(rho_plus, rho_minus)
    assert s1_res.is_ok()
    assert s1_res.value == Fraction(1, 1)

    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    qp = QuantumPresheaf(cs).assign_state(e0, rho_plus).assign_state(e1, rho_minus)
    coh = CechCohomology(qp)
    assert coh.try_coboundary_norm().value == Fraction(1, 1)
    assert coh.try_h1_obstruction().value == Fraction(1, 1)

    # Non-diagonal 3x3 difference with distinct rational eigenvalues (1/2, -1/3, -1/6)
    # rotated by Pythagorean unitary U = (1/5)[[3, -4, 0], [4, 3, 0], [0, 0, 5]]
    u_rot = BasicMatrix.from_rows(
        [
            [GaussianRational.new(Fraction(3, 5)), GaussianRational.new(Fraction(-4, 5)), _gi(0)],
            [GaussianRational.new(Fraction(4, 5)), GaussianRational.new(Fraction(3, 5)), _gi(0)],
            [_gi(0), _gi(0), _gi(1)],
        ]
    ).value
    diag_a = DensityMatrix.from_diagonal_probs((Fraction(3, 4), Fraction(1, 6), Fraction(1, 12)))
    diag_b = DensityMatrix.from_diagonal_probs((Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)))
    u_adj = adjoint(u_rot).value
    rot_a_mat = u_rot.mul(diag_a.matrix, _gi(0)).value.mul(u_adj, _gi(0)).value
    rot_b_mat = u_rot.mul(diag_b.matrix, _gi(0)).value.mul(u_adj, _gi(0)).value
    rot_a = DensityMatrixCandidate(rot_a_mat).validate().value
    rot_b = DensityMatrixCandidate(rot_b_mat).validate().value
    assert schatten1_distance(rot_a, rot_b) == Fraction(1, 2)

    # 3x3 difference with charpoly x*(x^2 - 3)/144 (rem_deg == 2, b0 < 0): IRRATIONAL_SPECTRUM
    third = Fraction(1, 3)
    twelfth = Fraction(1, 12)
    sqrt3_a = DensityMatrix.from_raw(
        3,
        (
            third + twelfth, twelfth, z,
            twelfth, third, twelfth,
            z, twelfth, third - twelfth,
        ),
    )
    mixed3 = DensityMatrix.maximally_mixed(3)
    sqrt3_res = try_schatten1_distance(sqrt3_a, mixed3)
    assert sqrt3_res.is_err() and sqrt3_res.is_refusal()
    assert sqrt3_res.error.code == "IRRATIONAL_SPECTRUM"

    # Irreducible cubic factor (rem_deg == 3): UNSUPPORTED_SPECTRUM, not IRRATIONAL_SPECTRUM
    # M = [[1, 1, 1], [1, 0, 0], [1, 0, -1]] has charpoly(M) = x^3 - 3x - 1 (irreducible over Q)
    cubic_a = DensityMatrix.from_raw(
        3,
        (
            third + twelfth, twelfth, twelfth,
            twelfth, third, z,
            twelfth, z, third - twelfth,
        ),
    )
    cubic_res = try_schatten1_distance(cubic_a, mixed3)
    assert cubic_res.is_err() and cubic_res.is_refusal()
    assert cubic_res.error.code == "UNSUPPORTED_SPECTRUM"


def test_review_finding4_mul_vec_and_seeds_reject_float_accumulators() -> None:
    """Finding 4 [P2]: Floating-point zero_val/one_val seeds are refused before arithmetic."""
    tiny = Fraction(1, 10**400)
    mat = BasicMatrix.from_rows([[tiny]]).value

    bad_mv = mat.mul_vec((Fraction(1),), 0.0)  # type: ignore[arg-type]
    assert bad_mv.is_err() and bad_mv.is_refusal()
    assert bad_mv.error.code == "FLOAT_FORBIDDEN"

    good_mv = mat.mul_vec((Fraction(1),), Fraction(0))
    assert good_mv.is_ok()
    assert good_mv.value == (tiny,)
    assert good_mv.value[0] > 0

    bad_mul = mat.mul(mat, 0.0)  # type: ignore[arg-type]
    assert bad_mul.is_err() and bad_mul.error.code == "FLOAT_FORBIDDEN"
    assert BasicMatrix.zero(0, 0, 0.0).error.code == "FLOAT_FORBIDDEN"
    assert BasicMatrix.identity(1, 0.0, Fraction(1)).error.code == "FLOAT_FORBIDDEN"
    assert BasicMatrix.identity(1, Fraction(0), 1.0).error.code == "FLOAT_FORBIDDEN"
