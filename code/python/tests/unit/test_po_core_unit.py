"""Unit tests for po.core and po.caqd Hamiltonian trace-defect models (TFQ-0609)."""

from dataclasses import replace
from fractions import Fraction
import pytest

from po.caqd import (
    build_concrete_4x4_two_qubit_hamiltonian_model,
    build_concrete_8x8_multi_edge_lattice_model,
    build_concrete_two_site_hamiltonian_model,
    certify_hamiltonian_short_time_defect,
    correlation_defect_op_4x4,
    edge_degree,
    embed_two_site_operator,
    graph_degree_factor,
    matrix_commutator,
    matrix_double_commutator,
    matrix_kron,
    matrix_kron_n,
    matrix_trace,
    multi_edge_hamiltonian_sum,
    partial_trace_a,
    partial_trace_b,
    partial_trace_except_pair,
    product_retract_4x4,
    vertex_degree,
)
from po.core import (
    Accepted,
    AuthorityEffect,
    GaussianRational,
    RationalMatrix,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_matrix,
    require_vector,
)


def test_float_firewall_rejects_float() -> None:
    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_fraction(1.5)
    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_fraction(0.0)
    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_vector([Fraction(1), 2.0])


def test_float_firewall_rejects_bool() -> None:
    with pytest.raises(TypeError, match="Boolean rejected in rational role"):
        require_fraction(True)
    with pytest.raises(TypeError, match="Boolean rejected in rational role"):
        require_fraction(False)
    with pytest.raises(TypeError, match="Boolean rejected in numeric role"):
        require_int(True)


def test_require_fraction_promotes_int() -> None:
    assert require_fraction(5) == Fraction(5, 1)
    assert require_fraction(-3) == Fraction(-3, 1)
    assert require_fraction(Fraction(2, 3)) == Fraction(2, 3)


def test_require_vector_and_matrix() -> None:
    vec = require_vector([1, 2, Fraction(3, 4)])
    assert vec == (Fraction(1), Fraction(2), Fraction(3, 4))

    mat = require_matrix([[1, 0], [0, 1]])
    assert mat == ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))


def test_gaussian_rational_arithmetic() -> None:
    z1 = GaussianRational(1, 2)
    z2 = GaussianRational(3, -4)

    # Addition & Subtraction
    assert z1 + z2 == GaussianRational(4, -2)
    assert z1 - z2 == GaussianRational(-2, 6)

    # Multiplication: (1+2i)(3-4i) = 3 - 4i + 6i + 8 = 11 + 2i
    assert z1 * z2 == GaussianRational(11, 2)

    # Conjugate & Norm squared
    assert z1.conj() == GaussianRational(1, -2)
    assert z1.norm_sq() == Fraction(5)

    # Division: z1 / z1 == 1
    assert z1 / z1 == GaussianRational(1, 0)

    # Zero division
    with pytest.raises(ZeroDivisionError):
        _ = z1 / GaussianRational(0, 0)


def test_rational_matrix_gaussian_elimination() -> None:
    # 2x2 invertible matrix
    mat = RationalMatrix.from_rows([[1, 2], [3, 4]])
    assert mat.rank() == 2
    assert len(mat.nullspace()) == 0

    # Matrix with nullspace
    singular = RationalMatrix.from_rows([[1, 2], [2, 4]])
    assert singular.rank() == 1
    null = singular.nullspace()
    assert len(null) == 1
    # Check that singular * null_vec == 0
    res = singular.matvec(null[0])
    assert res == (Fraction(0), Fraction(0))


def test_rop_types() -> None:
    acc = Accepted(value=42)
    assert acc.is_ok is True
    assert acc.authority_effect == AuthorityEffect.NONE
    assert acc.value == 42

    ref = Refused(code=RefusalCode.CERTIFICATE_MISMATCH, message="Tampered")
    assert ref.is_ok is False
    assert ref.code == RefusalCode.CERTIFICATE_MISMATCH


def test_po_receipts_verify_lean_receipt_file() -> None:
    from pathlib import Path
    from po.receipts import verify_lean_receipt_file

    repo_root = Path(__file__).resolve().parents[4]
    rec_path = repo_root / "docs" / "po_dual_witness_zero_gap_verification.json"
    res = verify_lean_receipt_file(rec_path, repo_root)
    assert res.is_ok is True
    assert res.value["verified"] is True


def test_concrete_two_site_hamiltonian_model_discharges_tfq_0609() -> None:
    h_mat = RationalMatrix.from_rows([[0, 1], [-1, 0]])
    rho_0 = RationalMatrix.from_rows([[13, 0], [0, -13]])
    comm1 = matrix_commutator(h_mat, rho_0)
    comm2 = matrix_double_commutator(h_mat, rho_0)
    assert comm1 != RationalMatrix.zeros(2, 2)
    assert comm2 != RationalMatrix.zeros(2, 2)

    model = build_concrete_two_site_hamiltonian_model()
    outcome = certify_hamiltonian_short_time_defect(model, t=1)
    assert isinstance(outcome, Accepted)
    cert = outcome.value
    assert cert.initial_defect_rate == Fraction(52)
    assert cert.correlation_second_deriv_norm == Fraction(48)
    assert cert.remainder_norm == Fraction(24)
    assert cert.scalar_remainder_shift == Fraction(-24)
    assert cert.trace_defect == Fraction(28)
    assert cert.lower_bound == Fraction(28)
    assert cert.trace_defect >= cert.lower_bound
    assert cert.positive_window is True


def test_hamiltonian_short_time_defect_rejects_violated_bounds() -> None:
    model = build_concrete_two_site_hamiltonian_model()

    # Negative time refused
    neg_t = certify_hamiltonian_short_time_defect(model, t=-1)
    assert isinstance(neg_t, Refused)
    assert neg_t.code == RefusalCode.INVALID_INPUT

    # Excessive two-site second derivative (> 24 * g^2) refused
    bad_ab = replace(model, rho_ab_ddot=RationalMatrix.from_rows([[0, 13], [12, 0]]))
    res_ab = certify_hamiltonian_short_time_defect(bad_ab, t=1)
    assert isinstance(res_ab, Refused)
    assert res_ab.code == RefusalCode.SCOPE_VIOLATION

    # Excessive Taylor remainder (> ||F_e''||_1 * t^2 / 2) refused
    bad_r2 = replace(model, r2_base=RationalMatrix.from_rows([[0, 13], [12, 0]]))
    res_r2 = certify_hamiltonian_short_time_defect(bad_r2, t=1)
    assert isinstance(res_r2, Refused)
    assert res_r2.code == RefusalCode.CERTIFICATE_MISMATCH


def test_4x4_two_qubit_kronecker_and_partial_trace_model() -> None:
    rho_a0 = RationalMatrix.from_rows([[1, 0], [0, 0]])
    rho_b0 = RationalMatrix.from_rows([[1, 0], [0, 0]])
    rho_ab0 = matrix_kron(rho_a0, rho_b0)

    assert rho_ab0.rows == 4 and rho_ab0.cols == 4
    assert matrix_trace(rho_a0) == Fraction(1)
    assert matrix_trace(rho_b0) == Fraction(1)
    assert matrix_trace(rho_ab0) == Fraction(1)
    assert partial_trace_b(rho_ab0) == rho_a0
    assert partial_trace_a(rho_ab0) == rho_b0
    assert product_retract_4x4(rho_ab0) == rho_ab0
    assert correlation_defect_op_4x4(rho_ab0) == RationalMatrix.zeros(4, 4)

    model_4x4 = build_concrete_4x4_two_qubit_hamiltonian_model()
    assert model_4x4.v1 != RationalMatrix.zeros(4, 4)
    assert partial_trace_a(model_4x4.v1) == RationalMatrix.zeros(2, 2)
    assert partial_trace_b(model_4x4.v1) == RationalMatrix.zeros(2, 2)

    outcome = certify_hamiltonian_short_time_defect(model_4x4, t=1)
    assert isinstance(outcome, Accepted)
    cert = outcome.value
    assert cert.initial_defect_rate == Fraction(52)
    assert cert.correlation_second_deriv_norm == Fraction(48)
    assert cert.remainder_norm == Fraction(24)
    assert cert.scalar_remainder_shift == Fraction(-24)
    assert cert.trace_defect == Fraction(28)
    assert cert.lower_bound == Fraction(28)
    assert cert.positive_window is True


def test_nsite_lattice_partial_trace_and_graph_degree_factor() -> None:
    rho0 = RationalMatrix.from_rows([[1, 0], [0, 0]])
    rho1 = RationalMatrix.from_rows([[0, 0], [0, 1]])
    rho2 = RationalMatrix.from_rows([[1, 2], [3, 0]])  # trace = 1
    rho3 = RationalMatrix.from_rows([[2, -1], [0, -1]])  # trace = 1

    # 3-site (8x8) and 4-site (16x16) product state marginal recovery via Tr_{\setminus {i,j}}
    rho_3site = matrix_kron_n((rho0, rho1, rho2))
    assert rho_3site.rows == 8 and rho_3site.cols == 8
    assert partial_trace_except_pair(rho_3site, 3, 0, 1) == matrix_kron(rho0, rho1)
    assert partial_trace_except_pair(rho_3site, 3, 0, 2) == matrix_kron(rho0, rho2)
    assert partial_trace_except_pair(rho_3site, 3, 1, 2) == matrix_kron(rho1, rho2)

    rho_4site = matrix_kron_n((rho0, rho1, rho2, rho3))
    assert rho_4site.rows == 16 and rho_4site.cols == 16
    for i in range(4):
        for j in range(i + 1, 4):
            reduced = partial_trace_except_pair(rho_4site, 4, i, j)
            assert reduced == matrix_kron((rho0, rho1, rho2, rho3)[i], (rho0, rho1, rho2, rho3)[j])
            assert correlation_defect_op_4x4(reduced) == RationalMatrix.zeros(4, 4)

    # Disjoint edge commutator vanishes under Tr_{\setminus {0,1}} on 4-site lattice
    h_23 = RationalMatrix.from_rows(
        [[0, 0, 0, 5], [0, 0, 0, 0], [0, 0, 0, 0], [-5, 0, 0, 0]]
    )
    h_23_4site = embed_two_site_operator(h_23, 4, 2, 3)
    comm_disj = matrix_commutator(h_23_4site, rho_4site)
    assert comm_disj != RationalMatrix.zeros(16, 16)
    assert partial_trace_except_pair(comm_disj, 4, 0, 1) == RationalMatrix.zeros(4, 4)

    # Verify 2 * deg_G(e) = 2 * (d_a + d_b - 2) across triangle and 4-site graphs
    triangle_edges = ((0, 1), (1, 2), (0, 2))
    assert vertex_degree(triangle_edges, 0) == 2
    assert vertex_degree(triangle_edges, 1) == 2
    assert edge_degree(triangle_edges, (0, 1)) == 2
    assert graph_degree_factor(triangle_edges, (0, 1)) == 2 * (2 + 2 - 2) == 4

    four_site_edges = ((0, 1), (0, 2), (0, 3), (1, 2))
    assert vertex_degree(four_site_edges, 0) == 3
    assert vertex_degree(four_site_edges, 1) == 2
    assert edge_degree(four_site_edges, (0, 1)) == 3
    assert graph_degree_factor(four_site_edges, (0, 1)) == 2 * (3 + 2 - 2) == 6

    # Concrete 8x8 multi-edge triangle Hamiltonian H = H_{01} + H_{12} + H_{02} certification
    model_8x8_reduced = build_concrete_8x8_multi_edge_lattice_model()
    outcome = certify_hamiltonian_short_time_defect(model_8x8_reduced, t=1)
    assert isinstance(outcome, Accepted)
    cert = outcome.value
    assert cert.initial_defect_rate == Fraction(52)
    assert cert.trace_defect == Fraction(28)
    assert cert.lower_bound == Fraction(28)
    assert cert.positive_window is True
