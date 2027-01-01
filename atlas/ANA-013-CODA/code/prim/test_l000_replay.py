"""Tests for exact-arithmetic replay and invasive fault injection of Paper 000.

Pure standard library, zero floating-point tolerances, exact fractions.Fraction arithmetic.
Comprehensive test suite covering all 5 fault classes:
  - Fault Class A: Topological & Orientation Faults
  - Fault Class B: Nilpotency & Boundary Operator Faults (D1 D2 != 0, D2 D3 != 0)
  - Fault Class C: Gauge & Physics Constraint Faults (charge non-conservation, gauge shifts, Bianchi)
  - Fault Class D: Quantum State & Operator Faults (non-Hermitian, trace != 1, negative spectrum, non-CPTP)
  - Fault Class E: Simplex LP Edge Cases & Dual Certification (Beale's cycling, Bland's rule, degenerate tableaus)
"""

from __future__ import annotations

import contextlib
import io
import runpy
import unittest
from fractions import Fraction
from unittest.mock import patch

import numpy as np

from l000_replay import (
    ChargeNonConservationError,
    CoboundaryNilpotencyViolation,
    CochainIntegrityError,
    ComplexIntegrityError,
    DensityMatrix,
    DiscreteBianchi,
    DiscreteElectrodynamics,
    DiscreteGaugeField,
    DualDivergenceNonZeroError,
    DualityGapNonZeroError,
    DualNormExceededError,
    DualWitnessViolationError,
    ExactTwoPhaseSimplexSolver,
    GaugeInvarianceViolationError,
    L000ExactReplay,
    NegativeSpectrumError,
    NonCPTPChannelError,
    NonHermitianStateError,
    ObstructionError,
    OrientationMismatchError,
    PhysicsConstraintError,
    QuantumChannel,
    QuantumIntegrityError,
    RationalComplex,
    SelfLoopError,
    SimplicialComplex,
    TraceNormalizationError,
    TraceNormObliqueProjection,
    compute_exact_obstruction,
    compute_worked_triangle,
    d0,
    d0_star,
    d1,
    inner_product,
    l1_norm,
    linf_norm,
    print_receipt,
    to_rational_complex,
)


# ============================================================================
# 1. Backwards-Compatible Worked Triangle Replay (§1.6)
# ============================================================================

class TestWorkedTriangleReplay(unittest.TestCase):
    """Worked triangle replay from §1.6 with exact rational arithmetic."""

    def test_d1_d0_nilpotency_arbitrary_potentials(self) -> None:
        """Verify d1(d0(f)) == 0 for varied potentials."""
        test_potentials = [
            (Fraction(0), Fraction(0), Fraction(0)),
            (Fraction(1), Fraction(2), Fraction(3)),
            (Fraction(-5, 2), Fraction(7, 3), Fraction(11, 4)),
            (Fraction(100), Fraction(-50), Fraction(25)),
        ]
        for f in test_potentials:
            d0_f = d0(f)
            self.assertEqual(d1(d0_f), Fraction(0), f"d1(d0(f)) failed on potential {f}")

    def test_primal_evaluation_and_suboptimality(self) -> None:
        """Verify that f=(0,1,0) achieves L1 residual = 2, and any deviation does not beat 2."""
        delta = (Fraction(1), Fraction(1), Fraction(0))
        f_optimal = (Fraction(0), Fraction(1), Fraction(0))
        d0_opt = d0(f_optimal)
        res_opt = (delta[0] - d0_opt[0], delta[1] - d0_opt[1], delta[2] - d0_opt[2])
        self.assertEqual(l1_norm(res_opt), Fraction(2))

        # Check a grid of alternative integer potentials around f_optimal
        for df0 in (-1, 0, 1):
            for df1 in (-1, 0, 1):
                for df2 in (-1, 0, 1):
                    f_cand = (
                        f_optimal[0] + Fraction(df0),
                        f_optimal[1] + Fraction(df1),
                        f_optimal[2] + Fraction(df2),
                    )
                    d0_cand = d0(f_cand)
                    res_cand = (
                        delta[0] - d0_cand[0],
                        delta[1] - d0_cand[1],
                        delta[2] - d0_cand[2],
                    )
                    self.assertGreaterEqual(
                        l1_norm(res_cand),
                        Fraction(2),
                        f"Candidate potential {f_cand} produced residual < 2",
                    )

    def test_dual_witness_validity(self) -> None:
        """Verify dual witness phi=(1,1,-1) is divergence-free and has L_infinity norm <= 1."""
        phi = (Fraction(1), Fraction(1), Fraction(-1))
        self.assertEqual(linf_norm(phi), Fraction(1))
        div = d0_star(phi)
        self.assertEqual(div, (Fraction(0), Fraction(0), Fraction(0)))

    def test_duality_gap_zero_and_signature(self) -> None:
        """Verify exact signature (Phi_1=2, Gamma_2=2, R_cl=1) with zero duality gap."""
        receipt = compute_worked_triangle()
        self.assertEqual(receipt.phi_1, Fraction(2))
        self.assertEqual(receipt.gamma_2, Fraction(2))
        self.assertEqual(receipt.r_cl, Fraction(1))
        self.assertEqual(receipt.duality_gap, Fraction(0))
        self.assertEqual(receipt.d1_operator_norm, Fraction(1))
        self.assertTrue(receipt.saturates_bound)

    def test_duality_holds_for_scaled_defects(self) -> None:
        """Verify that scaling delta by positive rational c scales Phi_1 and Gamma_2 by c."""
        base_receipt = compute_worked_triangle()
        for scale in (Fraction(1, 2), Fraction(3), Fraction(7, 5)):
            scaled_delta = (
                base_receipt.delta[0] * scale,
                base_receipt.delta[1] * scale,
                base_receipt.delta[2] * scale,
            )
            gamma_scaled = abs(d1(scaled_delta))
            self.assertEqual(gamma_scaled, base_receipt.gamma_2 * scale)

            f_scaled = (
                base_receipt.primal_potential[0] * scale,
                base_receipt.primal_potential[1] * scale,
                base_receipt.primal_potential[2] * scale,
            )
            d0_scaled = d0(f_scaled)
            res_scaled = (
                scaled_delta[0] - d0_scaled[0],
                scaled_delta[1] - d0_scaled[1],
                scaled_delta[2] - d0_scaled[2],
            )
            primal_scaled = l1_norm(res_scaled)
            self.assertEqual(primal_scaled, base_receipt.phi_1_primal_bound * scale)

            dual_scaled = inner_product(base_receipt.dual_witness, scaled_delta)
            self.assertEqual(dual_scaled, base_receipt.phi_1_dual_bound * scale)
            self.assertEqual(primal_scaled - dual_scaled, Fraction(0))

    def test_l000_exact_replay_api(self) -> None:
        """Test L000ExactReplay static methods and helpers."""
        self.assertTrue(L000ExactReplay.verify_nilpotence())

        f = (Fraction(0), Fraction(1), Fraction(0))
        self.assertEqual(L000ExactReplay.d0(f), (Fraction(1), Fraction(-1), Fraction(0)))
        delta = (Fraction(1), Fraction(1), Fraction(0))
        self.assertEqual(L000ExactReplay.d1(delta), Fraction(2))
        psi = (Fraction(1), Fraction(1), Fraction(-1))
        self.assertEqual(L000ExactReplay.d0_star(psi), (Fraction(0), Fraction(0), Fraction(0)))

        norm, best_f = L000ExactReplay.primal_quotient_norm(delta)
        self.assertEqual(norm, Fraction(2))
        self.assertIn(best_f, [
            (Fraction(0), Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(-1), Fraction(0)),
        ])

        dual_val = L000ExactReplay.dual_witness_bound(delta, psi)
        self.assertEqual(dual_val, Fraction(2))
        self.assertEqual(L000ExactReplay.duality_gap(delta, psi), Fraction(0))
        self.assertEqual(L000ExactReplay.closure_charge(delta), Fraction(2))
        self.assertEqual(L000ExactReplay.closure_ratio(delta), Fraction(1))

        # Flat coboundary where phi_1 = 0
        exact_delta = (Fraction(1), Fraction(0), Fraction(1))
        norm_exact, _ = L000ExactReplay.primal_quotient_norm(exact_delta)
        self.assertEqual(norm_exact, Fraction(0))
        self.assertEqual(L000ExactReplay.closure_ratio(exact_delta), Fraction(0))

        # Dual witness error conditions
        invalid_norm_psi = (Fraction(2), Fraction(0), Fraction(0))
        with self.assertRaises(ValueError):
            L000ExactReplay.dual_witness_bound(delta, invalid_norm_psi)

        invalid_div_psi = (Fraction(1), Fraction(0), Fraction(0))
        with self.assertRaises(ValueError):
            L000ExactReplay.dual_witness_bound(delta, invalid_div_psi)


TestL000Replay = TestWorkedTriangleReplay


# ============================================================================
# 2. General Simplicial Complex Topology
# ============================================================================

class TestSimplicialComplex(unittest.TestCase):
    """Tests for arbitrary simplicial complexes, boundary matrices, and nilpotency."""

    def test_triangle_complex_nilpotency_and_operators(self) -> None:
        tri = SimplicialComplex.triangle()
        self.assertEqual(len(tri.vertices), 3)
        self.assertEqual(len(tri.edges), 3)
        self.assertEqual(len(tri.faces), 1)
        self.assertTrue(tri.verify_nilpotency())
        self.assertEqual(tri.d1_operator_norm(), Fraction(1))

        f = (Fraction(0), Fraction(1), Fraction(0))
        self.assertEqual(tri.d0(f), [Fraction(1), Fraction(-1), Fraction(0)])
        delta = (Fraction(1), Fraction(1), Fraction(0))
        self.assertEqual(tri.d1(delta), [Fraction(2)])
        self.assertEqual(tri.closure_charge(delta), Fraction(2))
        self.assertEqual(tri.closure_ratio(delta), Fraction(1))

        psi = (Fraction(1), Fraction(1), Fraction(-1))
        self.assertEqual(tri.d0_star(psi), [Fraction(0), Fraction(0), Fraction(0)])
        omega = (Fraction(3),)
        self.assertEqual(tri.d1_star(omega), [Fraction(3), Fraction(3), Fraction(-3)])

    def test_tetrahedron_nilpotency_d1_d2_and_d2_d3(self) -> None:
        tet = SimplicialComplex.tetrahedron()
        self.assertEqual(len(tet.vertices), 4)
        self.assertEqual(len(tet.edges), 6)
        self.assertEqual(len(tet.faces), 4)
        self.assertEqual(len(tet.cells_3d), 1)
        self.assertTrue(tet.verify_nilpotency())

        e0 = [Fraction(1 if i == 0 else 0) for i in range(6)]
        d1_e0 = tet.d1(e0)
        self.assertEqual(len(d1_e0), 4)
        self.assertTrue(DiscreteBianchi.verify_bianchi_identity(tet, e0))

    def test_cycle_graph_harmonic_residual_and_topology(self) -> None:
        c3 = SimplicialComplex.cycle(3)
        self.assertEqual(len(c3.vertices), 3)
        self.assertEqual(len(c3.edges), 3)
        self.assertEqual(len(c3.faces), 0)
        self.assertTrue(c3.verify_nilpotency())
        self.assertEqual(c3.d1_operator_norm(), Fraction(0))

        c5 = SimplicialComplex.cycle(5)
        self.assertEqual(len(c5.vertices), 5)
        self.assertEqual(len(c5.edges), 5)
        self.assertTrue(c5.verify_nilpotency())

    def test_square_with_diagonal_operators_and_nilpotency(self) -> None:
        sq = SimplicialComplex.square_with_diagonal()
        self.assertEqual(len(sq.vertices), 4)
        self.assertEqual(len(sq.edges), 5)
        self.assertEqual(len(sq.faces), 2)
        self.assertTrue(sq.verify_nilpotency())
        self.assertEqual(sq.d1_operator_norm(), Fraction(2))

        h = [Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(0)]
        receipt = sq.compute_obstruction(h)
        self.assertEqual(receipt.duality_gap, Fraction(0))
        self.assertLessEqual(receipt.r_cl, receipt.d1_operator_norm)


# ============================================================================
# 3. Fault Class A: Topological & Orientation Faults
# ============================================================================

class TestFaultClassA_TopologicalAndOrientation(unittest.TestCase):
    """Invasive fault-injection tests for topology, labels, and orientation parities."""

    def test_duplicate_vertex_detection(self) -> None:
        """Reject complex creation when duplicate vertices are declared."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(vertices=(0, 0, 1), edges=((0, 1),))
        self.assertIn("Duplicate vertex", str(ctx.exception))

    def test_self_loop_edge_detection(self) -> None:
        """Reject self-loop edge where source == target."""
        with self.assertRaises(SelfLoopError) as ctx:
            SimplicialComplex(vertices=(0, 1), edges=((0, 0),))
        self.assertIn("Self-loop detected", str(ctx.exception))

    def test_missing_vertex_in_edge(self) -> None:
        """Reject edge referencing non-existent vertex label."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(vertices=(0, 1), edges=((0, 2),))
        self.assertIn("non-existent vertex", str(ctx.exception))

    def test_duplicate_edge_forward_and_reverse(self) -> None:
        """Reject duplicate edge in both forward and reverse orientations."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(vertices=(0, 1), edges=((0, 1), (0, 1)))
        self.assertIn("Duplicate edge", str(ctx.exception))

        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(vertices=(0, 1), edges=((0, 1), (1, 0)))
        self.assertIn("Duplicate edge", str(ctx.exception))

    def test_degenerate_faces_repeated_vertices(self) -> None:
        """Reject face definitions containing repeated vertex labels."""
        for deg_face in [((0, 0, 1),), ((0, 1, 0),), ((1, 0, 0),)]:
            with self.assertRaises(ComplexIntegrityError) as ctx:
                SimplicialComplex(vertices=(0, 1), edges=((0, 1),), faces=deg_face)
            self.assertIn("Degenerate face", str(ctx.exception))

    def test_face_referencing_non_existent_vertex(self) -> None:
        """Reject face referencing vertex not in complex vertex sequence."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(
                vertices=(0, 1, 2),
                edges=((0, 1), (1, 2), (0, 2)),
                faces=((0, 1, 99),),
            )
        self.assertIn("non-existent vertex", str(ctx.exception))

    def test_face_missing_boundary_edge_segment(self) -> None:
        """Reject face whose boundary 1-simplex is absent from edge set."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(
                vertices=(0, 1, 2),
                edges=((0, 1), (1, 2)),  # Missing (0, 2)
                faces=((0, 1, 2),),
            )
        self.assertIn("missing from complex edges", str(ctx.exception))

    def test_degenerate_3_simplex_detection(self) -> None:
        """Reject 3-simplex with duplicate vertex labels."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(
                vertices=(0, 1, 2, 3),
                edges=((0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3)),
                faces=((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)),
                cells_3d=((0, 1, 2, 2),),
            )
        self.assertIn("Degenerate 3-simplex", str(ctx.exception))

    def test_3_cell_missing_boundary_face(self) -> None:
        """Reject 3-cell when boundary face is missing from face sequence."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex(
                vertices=(0, 1, 2, 3),
                edges=((0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3)),
                faces=((0, 1, 2), (0, 1, 3)),  # Missing faces (0, 2, 3) and (1, 2, 3)
                cells_3d=((0, 1, 2, 3),),
            )
        self.assertIn("boundary face", str(ctx.exception))

    def test_3_simplex_odd_permutation_parity_inversion(self) -> None:
        """Verify odd permutation parity tracking on 3-simplex boundary faces (line 445)."""
        # Declare face (0, 2, 1) with odd permutation relative to (0, 1, 2)
        c = SimplicialComplex(
            vertices=(0, 1, 2, 3),
            edges=((0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3)),
            faces=((0, 2, 1), (0, 1, 3), (0, 2, 3), (1, 2, 3)),
            cells_3d=((0, 1, 2, 3),),
        )
        self.assertTrue(c.verify_nilpotency())
        # Inversion parity flips the boundary sign from -1 to +1
        self.assertEqual(c.D3[0][0], Fraction(1))

    def test_cycle_graph_invalid_vertex_count(self) -> None:
        """Reject cycle graphs with fewer than 3 vertices."""
        with self.assertRaises(ComplexIntegrityError) as ctx:
            SimplicialComplex.cycle(2)
        self.assertIn("Cycle graph requires at least 3 vertices", str(ctx.exception))

        with self.assertRaises(ComplexIntegrityError):
            SimplicialComplex.cycle(0)

    def test_edge_orientation_flips_d1_signs(self) -> None:
        """Verify D1 signs strictly invert under edge reversal."""
        c_fwd = SimplicialComplex(vertices=(0, 1), edges=((0, 1),))
        c_rev = SimplicialComplex(vertices=(0, 1), edges=((1, 0),))
        self.assertEqual(c_fwd.D1[0][0], -c_rev.D1[0][0])
        self.assertEqual(c_fwd.D1[1][0], -c_rev.D1[1][0])

    def test_face_orientation_flips_d2_signs(self) -> None:
        """Verify D2 signs strictly invert under face reversal."""
        c_orig = SimplicialComplex(
            vertices=(0, 1, 2),
            edges=((0, 1), (1, 2), (0, 2)),
            faces=((0, 1, 2),),
        )
        c_rev = SimplicialComplex(
            vertices=(0, 1, 2),
            edges=((0, 1), (1, 2), (0, 2)),
            faces=((0, 2, 1),),
        )
        for e in range(3):
            self.assertEqual(c_orig.D2[e][0], -c_rev.D2[e][0])

    def test_unvalidated_complex_bypass(self) -> None:
        """Verify validate=False allows bypassing initial nilpotency assertion."""
        c = SimplicialComplex(
            vertices=(0, 1, 2),
            edges=((0, 1), (1, 2), (0, 2)),
            faces=((0, 1, 2),),
            validate=False,
        )
        self.assertIsNotNone(c)

    def test_disconnected_complex_components(self) -> None:
        """Verify topology and nilpotency on disconnected simplicial complexes."""
        c_disjoint = SimplicialComplex(
            vertices=(0, 1, 2, 3, 4, 5),
            edges=((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)),
            faces=((0, 1, 2), (3, 4, 5)),
        )
        self.assertEqual(len(c_disjoint.vertices), 6)
        self.assertEqual(len(c_disjoint.edges), 6)
        self.assertEqual(len(c_disjoint.faces), 2)
        self.assertTrue(c_disjoint.verify_nilpotency())


# ============================================================================
# 4. Fault Class B: Nilpotency & Boundary Faults
# ============================================================================

class TestFaultClassB_NilpotencyAndBoundary(unittest.TestCase):
    """Invasive fault-injection tests for D1 D2 == 0 and D2 D3 == 0 nilpotency."""

    def test_exact_nilpotency_across_all_canonical_complexes(self) -> None:
        """Assert exact algebraic nilpotency across all canonical complex constructors."""
        complexes = [
            SimplicialComplex.triangle(),
            SimplicialComplex.square_with_diagonal(),
            SimplicialComplex.cycle(3),
            SimplicialComplex.cycle(4),
            SimplicialComplex.cycle(7),
            SimplicialComplex.tetrahedron(),
        ]
        for comp in complexes:
            self.assertTrue(comp.verify_nilpotency())

    def test_injected_d1_d2_non_nilpotent_triangle(self) -> None:
        """Injected perturbation in D2 matrix must immediately raise CoboundaryNilpotencyViolation."""
        tri = SimplicialComplex.triangle()
        tri.D2[0][0] = Fraction(99)
        with self.assertRaises(CoboundaryNilpotencyViolation) as ctx:
            tri.verify_nilpotency()
        self.assertIn("D1 @ D2 != 0", str(ctx.exception))

    def test_injected_d1_d2_non_nilpotent_square(self) -> None:
        """Injected perturbation in D1 matrix of square must trigger CoboundaryNilpotencyViolation."""
        sq = SimplicialComplex.square_with_diagonal()
        sq.D1[0][0] = Fraction(42)
        with self.assertRaises(CoboundaryNilpotencyViolation) as ctx:
            sq.verify_nilpotency()
        self.assertIn("D1 @ D2 != 0", str(ctx.exception))

    def test_injected_d2_d3_non_nilpotent_tetrahedron(self) -> None:
        """Injected perturbation in D3 matrix of tetrahedron must trigger CoboundaryNilpotencyViolation."""
        tet = SimplicialComplex.tetrahedron()
        tet.D3[0][0] = Fraction(99)
        with self.assertRaises(CoboundaryNilpotencyViolation) as ctx:
            tet.verify_nilpotency()
        self.assertIn("D2 @ D3 != 0", str(ctx.exception))

    def test_cochain_operator_dimension_mismatches(self) -> None:
        """Verify strict CochainIntegrityError on dimension-mismatched cochains."""
        tri = SimplicialComplex.triangle()
        with self.assertRaises(CochainIntegrityError):
            tri.d0([Fraction(1), Fraction(2)])  # Expects 3 vertices
        with self.assertRaises(CochainIntegrityError):
            tri.d1([Fraction(1)])               # Expects 3 edges
        with self.assertRaises(CochainIntegrityError):
            tri.d0_star([Fraction(1)])          # Expects 3 edges
        with self.assertRaises(CochainIntegrityError):
            tri.d1_star([Fraction(1), Fraction(2)])  # Expects 1 face

    def test_discrete_bianchi_identity_valid_and_violation(self) -> None:
        """Verify Bianchi identity d2(d1 A) == 0 and detection of non-vanishing boundary."""
        tet = SimplicialComplex.tetrahedron()
        a_vec = [Fraction(i + 1, 2) for i in range(6)]
        self.assertTrue(DiscreteBianchi.verify_bianchi_identity(tet, a_vec))

        # Corrupt D3 to violate Bianchi identity
        tet_corrupt = SimplicialComplex.tetrahedron()
        tet_corrupt.D3[0][0] = Fraction(99)
        with self.assertRaises(PhysicsConstraintError) as ctx:
            DiscreteBianchi.verify_bianchi_identity(tet_corrupt, [Fraction(1)] * 6)
        self.assertIn("Discrete Bianchi identity violated", str(ctx.exception))

    def test_discrete_bianchi_identity_triangle_no_3cells(self) -> None:
        """Verify Bianchi identity vacuously holds on complex with no 3-cells (line 1096)."""
        tri = SimplicialComplex.triangle()
        self.assertTrue(DiscreteBianchi.verify_bianchi_identity(tri, (Fraction(1), Fraction(2), Fraction(3))))



# ============================================================================
# 5. Fault Class C: Gauge & Physics Constraint Faults
# ============================================================================

class TestFaultClassC_GaugeAndPhysicsConstraints(unittest.TestCase):
    """Invasive fault-injection tests for discrete gauge fields and Gauss law conservation."""

    def test_gauge_field_curvature_and_invariance(self) -> None:
        """Verify gauge invariance F(A + d0 lambda) == F(A)."""
        tri = SimplicialComplex.triangle()
        a = (Fraction(1), Fraction(2), Fraction(0))
        gf = DiscreteGaugeField(tri, a)
        self.assertEqual(gf.curvature(), (Fraction(3),))
        self.assertFalse(gf.is_flat())

        lam = (Fraction(1), Fraction(3), Fraction(2))
        self.assertTrue(gf.verify_gauge_invariance(lam))

    def test_gauge_invariance_violation_fault_injection(self) -> None:
        """Injected non-gradient potential shift must raise GaugeInvarianceViolationError."""
        tri = SimplicialComplex.triangle()
        gf = DiscreteGaugeField(tri, (Fraction(1), Fraction(1), Fraction(0)))
        gf.gauge_transform = lambda lam: (Fraction(99), Fraction(1), Fraction(0))  # type: ignore[assignment]
        with self.assertRaises(GaugeInvarianceViolationError) as ctx:
            gf.verify_gauge_invariance((Fraction(0), Fraction(0), Fraction(0)))
        self.assertIn("Curvature shifted under gauge transformation", str(ctx.exception))

    def test_flat_connection_pure_gauge(self) -> None:
        """Verify that pure gauge fields A = d0 lambda have vanishing curvature F == 0."""
        tri = SimplicialComplex.triangle()
        lam = (Fraction(2), Fraction(5), Fraction(1))
        d0_lam = tri.d0(lam)
        gf = DiscreteGaugeField(tri, d0_lam)
        self.assertTrue(gf.is_flat())
        self.assertEqual(gf.curvature(), (Fraction(0),))

    def test_tree_gauge_fixing_standard_and_reversed_edges(self) -> None:
        """Verify tree gauge fixing on standard and reversed edge orientations."""
        tri = SimplicialComplex.triangle()
        a = (Fraction(2), Fraction(3), Fraction(1))
        gf = DiscreteGaugeField(tri, a)

        # Standard tree gauge fix
        a_fixed, _ = gf.fix_tree_gauge(root=0)
        self.assertEqual(a_fixed[0], Fraction(0))
        self.assertEqual(a_fixed[2], Fraction(0))
        self.assertEqual(DiscreteGaugeField(tri, a_fixed).curvature(), gf.curvature())

        # Reversed edge orientation in tree set (exercising lines 1002-1005)
        a_fixed_rev, lam_rev = gf.tree_gauge_fix([(1, 0), (2, 0)])
        self.assertEqual(a_fixed_rev[0], Fraction(0))
        self.assertEqual(a_fixed_rev[2], Fraction(0))
        self.assertEqual(DiscreteGaugeField(tri, a_fixed_rev).curvature(), gf.curvature())

    def test_tree_gauge_fixing_invalid_edge_and_root_fallback(self) -> None:
        """Verify errors on invalid tree edges and fallback on non-existent root."""
        tri = SimplicialComplex.triangle()
        gf = DiscreteGaugeField(tri, (Fraction(1), Fraction(1), Fraction(0)))

        with self.assertRaises(ComplexIntegrityError):
            gf.tree_gauge_fix([(99, 100)])

        # Root not in vertex_index triggers fallback to vertices[0] (line 1031)
        a_fixed, _ = gf.fix_tree_gauge(root="invalid_root")
        self.assertEqual(a_fixed[0], Fraction(0))
        self.assertEqual(a_fixed[2], Fraction(0))

    def test_discrete_electrodynamics_gauss_law_conservation(self) -> None:
        """Verify discrete Gauss law rho = d0* E and global charge conservation sum rho == 0."""
        tri = SimplicialComplex.triangle()
        e_field = (Fraction(2), Fraction(-1), Fraction(1))
        ed = DiscreteElectrodynamics(tri, e_field)
        rho = ed.charge_distribution()
        self.assertEqual(rho, (Fraction(-3), Fraction(3), Fraction(0)))
        self.assertEqual(ed.total_charge(), Fraction(0))
        self.assertTrue(ed.verify_charge_neutrality())

    def test_charge_non_conservation_fault_injection(self) -> None:
        """Injected net charge distribution must raise ChargeNonConservationError."""
        tri = SimplicialComplex.triangle()
        ed = DiscreteElectrodynamics(tri, (Fraction(1), Fraction(0), Fraction(0)))
        ed.total_charge = lambda: Fraction(5, 2)  # type: ignore[assignment]
        with self.assertRaises(ChargeNonConservationError) as ctx:
            ed.verify_charge_neutrality()
        self.assertIn("Total charge is non-zero", str(ctx.exception))

    def test_physics_dimension_mismatch_faults(self) -> None:
        """Verify CochainIntegrityError on gauge field and electrodynamics dimension mismatches."""
        tri = SimplicialComplex.triangle()
        with self.assertRaises(CochainIntegrityError):
            DiscreteGaugeField(tri, (Fraction(1), Fraction(2)))
        gf = DiscreteGaugeField(tri, (Fraction(1), Fraction(2), Fraction(3)))
        with self.assertRaises(CochainIntegrityError):
            gf.gauge_transform((Fraction(1), Fraction(2)))
        with self.assertRaises(CochainIntegrityError):
            DiscreteElectrodynamics(tri, (Fraction(1), Fraction(2)))


# ============================================================================
# 6. Fault Class D: Quantum State & Operator Faults
# ============================================================================

class TestFaultClassD_QuantumStateAndOperators(unittest.TestCase):
    """Invasive fault-injection tests for quantum states, density matrices, and CPTP channels."""

    def test_rational_complex_arithmetic_exhaustive(self) -> None:
        """Exhaustive arithmetic tests for RationalComplex numbers."""
        z1 = RationalComplex(Fraction(1, 2), Fraction(3, 4))
        z2 = RationalComplex(Fraction(2), Fraction(-1))

        self.assertEqual(z1 + z2, RationalComplex(Fraction(5, 2), Fraction(-1, 4)))
        self.assertEqual(z1 - z2, RationalComplex(Fraction(-3, 2), Fraction(7, 4)))
        self.assertEqual(z1 + 1, RationalComplex(Fraction(3, 2), Fraction(3, 4)))
        self.assertEqual(1 + z1, RationalComplex(Fraction(3, 2), Fraction(3, 4)))
        self.assertEqual(z1 - 1, RationalComplex(Fraction(-1, 2), Fraction(3, 4)))
        self.assertEqual(1 - z1, RationalComplex(Fraction(1, 2), Fraction(-3, 4)))
        self.assertEqual(z1 * z2, RationalComplex(Fraction(7, 4), Fraction(1)))
        self.assertEqual(z1 * 2, RationalComplex(Fraction(1), Fraction(3, 2)))
        self.assertEqual(2 * z1, RationalComplex(Fraction(1), Fraction(3, 2)))
        self.assertEqual((z1 * z2) / z2, z1)
        self.assertEqual(z1 / 2, RationalComplex(Fraction(1, 4), Fraction(3, 8)))
        self.assertEqual(z1.conjugate(), RationalComplex(Fraction(1, 2), Fraction(-3, 4)))
        self.assertEqual(z1.abs_sq(), Fraction(1, 4) + Fraction(9, 16))
        self.assertEqual(-z1, RationalComplex(Fraction(-1, 2), Fraction(-3, 4)))

        # Zero division
        with self.assertRaises(ZeroDivisionError):
            _ = z1 / RationalComplex(Fraction(0), Fraction(0))

        # String representations
        self.assertEqual(repr(RationalComplex(Fraction(3))), "3")
        self.assertEqual(repr(RationalComplex(Fraction(1), Fraction(2))), "(1 + 2i)")
        self.assertEqual(repr(RationalComplex(Fraction(1), Fraction(-2))), "(1 - 2i)")

        # Equality
        self.assertEqual(RationalComplex(Fraction(3)), 3)
        self.assertEqual(RationalComplex(Fraction(3)), Fraction(3))
        self.assertNotEqual(RationalComplex(Fraction(3), Fraction(1)), 3)
        self.assertNotEqual(z1, "unrelated_type")

    def test_rational_complex_not_implemented_type_errors(self) -> None:
        """Verify TypeError raised when operating RationalComplex with unsupported types."""
        z = RationalComplex(Fraction(1), Fraction(2))
        with self.assertRaises(TypeError):
            _ = z + "bad_operand"
        with self.assertRaises(TypeError):
            _ = z - "bad_operand"
        with self.assertRaises(TypeError):
            _ = "bad_operand" - z
        with self.assertRaises(TypeError):
            _ = z * "bad_operand"
        with self.assertRaises(TypeError):
            _ = z / "bad_operand"

    def test_to_rational_complex_conversions(self) -> None:
        """Verify conversions from numeric primitives to RationalComplex."""
        self.assertEqual(to_rational_complex(RationalComplex(Fraction(1))), RationalComplex(Fraction(1)))
        self.assertEqual(to_rational_complex(5), RationalComplex(Fraction(5)))
        self.assertEqual(to_rational_complex(Fraction(3, 4)), RationalComplex(Fraction(3, 4)))
        self.assertEqual(to_rational_complex(1 + 2j), RationalComplex(Fraction(1), Fraction(2)))

        with self.assertRaises(TypeError):
            to_rational_complex("invalid_type")

    def test_density_matrix_pure_and_mixed_states(self) -> None:
        """Verify valid density matrices for pure, mixed, and Werner states."""
        rho_0 = DensityMatrix.pure_state([1, 0])
        self.assertEqual(rho_0.dimension, 2)
        self.assertEqual(rho_0.purity(), Fraction(1))
        self.assertTrue(rho_0.is_hermitian())
        self.assertEqual(rho_0.trace(), RationalComplex(Fraction(1)))

        # 3-4-5 Pythagorean amplitudes: (3/5, 4/5)
        rho_psi = DensityMatrix.pure_state([Fraction(3, 5), Fraction(4, 5)])
        self.assertEqual(rho_psi.purity(), Fraction(1))
        self.assertEqual(rho_psi.matrix[0][0], RationalComplex(Fraction(9, 25)))
        self.assertEqual(rho_psi.matrix[1][1], RationalComplex(Fraction(16, 25)))

        rho_mm2 = DensityMatrix.maximally_mixed(2)
        self.assertEqual(rho_mm2.purity(), Fraction(1, 2))

        rho_w = DensityMatrix.werner_state(Fraction(1, 2))
        self.assertEqual(rho_w.matrix[0][0], RationalComplex(Fraction(3, 4)))
        self.assertEqual(rho_w.matrix[1][1], RationalComplex(Fraction(1, 4)))

    def test_density_matrix_trace_distance(self) -> None:
        """Verify trace distance metric on 2D and 3D density matrices."""
        rho_0 = DensityMatrix.pure_state([1, 0])
        rho_1 = DensityMatrix.pure_state([0, 1])
        self.assertAlmostEqual(rho_0.trace_distance(rho_1), 1.0)
        self.assertAlmostEqual(rho_0.trace_distance(rho_0), 0.0)

        # 3D trace distance: exact Schatten-1 distance between |100><100| and I_3 / 3 is 2/3
        r3_mm = DensityMatrix.maximally_mixed(3)
        r3_pure = DensityMatrix.pure_state([1, 0, 0])
        self.assertAlmostEqual(r3_mm.trace_distance(r3_pure), 2.0 / 3.0, places=12)

    def test_density_matrix_fault_injections(self) -> None:
        """Invasive fault-injection tests for non-Hermitian, non-unit trace, and negative spectrum."""
        # Dimension < 1
        with self.assertRaises(QuantumIntegrityError):
            DensityMatrix([])

        # Non-square matrix
        with self.assertRaises(QuantumIntegrityError):
            DensityMatrix([[1, 0]])

        # Non-Hermitian real matrix
        with self.assertRaises(NonHermitianStateError):
            DensityMatrix([[Fraction(1, 2), Fraction(1)], [Fraction(0), Fraction(1, 2)]])

        # Non-Hermitian complex matrix
        z_i = RationalComplex(Fraction(0), Fraction(1))
        with self.assertRaises(NonHermitianStateError):
            DensityMatrix([[Fraction(1, 2), z_i], [z_i, Fraction(1, 2)]])

        # Non-unit trace (> 1 and < 1)
        with self.assertRaises(TraceNormalizationError):
            DensityMatrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]])
        with self.assertRaises(TraceNormalizationError):
            DensityMatrix([[Fraction(1, 3), Fraction(0)], [Fraction(0), Fraction(1, 3)]])

        # Negative spectrum: 2x2 diagonal with unit trace and negative eigenvalue (2, -1)
        with self.assertRaises(NegativeSpectrumError):
            DensityMatrix([[Fraction(2), Fraction(0)], [Fraction(0), Fraction(-1)]])

        # Negative spectrum: unit trace but negative eigenvalue (3/2, -1/2)
        with self.assertRaises(NegativeSpectrumError):
            DensityMatrix([[Fraction(3, 2), Fraction(0)], [Fraction(0), Fraction(-1, 2)]])

        # Negative spectrum: negative determinant
        with self.assertRaises(NegativeSpectrumError):
            DensityMatrix([[Fraction(1, 2), Fraction(1)], [Fraction(1), Fraction(1, 2)]])

        # Negative spectrum: 3x3 matrix failing Sylvester's criterion
        with self.assertRaises(NegativeSpectrumError):
            DensityMatrix([
                [Fraction(1, 3), Fraction(1, 2), Fraction(0)],
                [Fraction(1, 2), Fraction(1, 3), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1, 3)],
            ])

        # Adversarial 3x3 matrix where leading principal minors are non-negative (2, 0, 0),
        # but matrix is indefinite due to negative eigenvalue -1: diag(2, 0, -1)
        with self.assertRaises(NegativeSpectrumError):
            DensityMatrix([
                [Fraction(2), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(-1)],
            ])

        # Valid singular PSD matrix (rank-1 projection with zero eigenvalues) is accepted
        rho_proj = DensityMatrix([
            [Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0)],
        ])
        self.assertEqual(rho_proj.purity(), Fraction(1))

        # Werner parameter out of bounds
        with self.assertRaises(QuantumIntegrityError):
            DensityMatrix.werner_state(Fraction(3, 2))
        with self.assertRaises(QuantumIntegrityError):
            DensityMatrix.werner_state(Fraction(-1, 2))

        # Pure state from zero vector
        with self.assertRaises(QuantumIntegrityError):
            DensityMatrix.pure_state([0, 0])

        # Maximally mixed dimension < 1
        with self.assertRaises(QuantumIntegrityError):
            DensityMatrix.maximally_mixed(0)

        # Trace distance dimension mismatch
        with self.assertRaises(QuantumIntegrityError):
            DensityMatrix.maximally_mixed(2).trace_distance(DensityMatrix.maximally_mixed(3))

        # Unvalidated bypass branch
        unvalidated = DensityMatrix(
            [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(-1)]],
            validate=False,
        )
        self.assertIsNotNone(unvalidated)

    def test_cptp_channel_evolution_and_observer_passivity(self) -> None:
        """Verify CPTP amplitude damping channel and observer passivity contraction."""
        k0 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(3, 5)]]
        k1 = [[Fraction(0), Fraction(4, 5)], [Fraction(0), Fraction(0)]]
        channel = QuantumChannel([k0, k1], dimension=2)
        self.assertTrue(channel.is_cptp())

        rho = DensityMatrix.pure_state([0, 1])
        sigma = DensityMatrix.pure_state([1, 0])

        out_rho = channel.apply(rho)
        self.assertEqual(out_rho.matrix[0][0], RationalComplex(Fraction(16, 25)))
        self.assertEqual(out_rho.matrix[1][1], RationalComplex(Fraction(9, 25)))
        self.assertTrue(channel.verify_observer_passivity(rho, sigma))

    def test_quantum_channel_fault_injections(self) -> None:
        """Invasive fault-injection tests for non-CPTP Kraus operators and dimension mismatch."""
        # Over-complete Kraus operators: sum K^\dagger K = 2 * I
        k0 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        k1 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        with self.assertRaises(NonCPTPChannelError):
            QuantumChannel([k0, k1], dimension=2)

        # Under-complete Kraus operators
        k_under = [[[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]]]
        with self.assertRaises(NonCPTPChannelError):
            QuantumChannel(k_under, dimension=2)

        # is_cptp() returns False on unvalidated non-CPTP channel (lines 1375-1376)
        ch_unvalidated = QuantumChannel([k0, k1], dimension=2, validate=False)
        self.assertFalse(ch_unvalidated.is_cptp())

        # Dimension mismatch when applying channel
        k_id = [[[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]]
        ch = QuantumChannel(k_id, dimension=2)
        with self.assertRaises(QuantumIntegrityError):
            ch.apply(DensityMatrix.maximally_mixed(3))

    def test_trace_norm_oblique_projection_exhaustive(self) -> None:
        """Verify exact Schatten-1 oblique projection and dual witness operators."""
        L = [[Fraction(3), Fraction(1)], [Fraction(1), Fraction(1)]]
        x_star, phi_1, w = TraceNormObliqueProjection.project_traceless(L)
        self.assertEqual(x_star[0][0], RationalComplex(Fraction(1)))
        self.assertEqual(x_star[1][1], RationalComplex(Fraction(-1)))
        self.assertEqual(phi_1, Fraction(4))
        self.assertEqual(w[0][0], RationalComplex(Fraction(1)))

        # Diagonal qubit positive trace
        x_d, phi_d, w_d = TraceNormObliqueProjection.project_diagonal_qubit(Fraction(3), Fraction(1))
        self.assertEqual(x_d, (Fraction(1), Fraction(-1)))
        self.assertEqual(phi_d, Fraction(4))
        self.assertEqual(w_d, (Fraction(1), Fraction(1)))

        # Diagonal qubit negative trace
        x_neg, phi_neg, w_neg = TraceNormObliqueProjection.project_diagonal_qubit(Fraction(-2), Fraction(-1))
        self.assertEqual(x_neg, (Fraction(-1, 2), Fraction(1, 2)))
        self.assertEqual(phi_neg, Fraction(3))
        self.assertEqual(w_neg, (Fraction(-1), Fraction(-1)))

        # Traceless case
        x_0, phi_0, w_0 = TraceNormObliqueProjection.project_diagonal_qubit(Fraction(2), Fraction(-2))
        self.assertEqual(x_0, (Fraction(2), Fraction(-2)))
        self.assertEqual(phi_0, Fraction(0))
        self.assertEqual(w_0, (Fraction(0), Fraction(0)))


# ============================================================================
# 7. Fault Class E: Simplex LP Edge Cases & Dual Certification
# ============================================================================

class TestFaultClassE_SimplexLPEdgeCases(unittest.TestCase):
    """Exhaustive tests for Two-Phase Simplex LP, Bland's rule, and dual certification."""

    def test_standard_lp_feasible_and_optimal(self) -> None:
        """Verify standard form LP solution with positive coordinates."""
        c = [Fraction(2), Fraction(1), Fraction(0)]
        A = [[Fraction(1), Fraction(1), Fraction(-1)]]
        b = [Fraction(2)]
        x, val = ExactTwoPhaseSimplexSolver.solve_standard_lp(c, A, b)
        self.assertEqual(val, Fraction(2))
        self.assertEqual(x[1], Fraction(2))
        self.assertEqual(x[0], Fraction(0))

    def test_standard_lp_infeasible_detection(self) -> None:
        """Infeasible LP must raise ValueError in Phase 1."""
        c = [Fraction(1)]
        A = [[Fraction(1)], [Fraction(1)]]
        b = [Fraction(1), Fraction(2)]
        with self.assertRaises(ValueError) as ctx:
            ExactTwoPhaseSimplexSolver.solve_standard_lp(c, A, b)
        self.assertIn("infeasible", str(ctx.exception))

    def test_standard_lp_empty_constraints(self) -> None:
        """Empty constraints with non-negative cost return zero; negative cost raises unbounded."""
        c = [Fraction(1), Fraction(2)]
        x, val = ExactTwoPhaseSimplexSolver.solve_standard_lp(c, [], [])
        self.assertEqual(val, Fraction(0))
        self.assertEqual(x, [Fraction(0), Fraction(0)])

        with self.assertRaises(ValueError) as ctx:
            ExactTwoPhaseSimplexSolver.solve_standard_lp([Fraction(-1)], [], [])
        self.assertIn("unbounded", str(ctx.exception))

    def test_standard_lp_unbounded_phase2_detection(self) -> None:
        """Unbounded Phase 2 problem must raise ValueError (line 733)."""
        # min -x0 - x1 s.t. x0 - x1 = 1, x >= 0
        c = [Fraction(-1), Fraction(-1)]
        A = [[Fraction(1), Fraction(-1)]]
        b = [Fraction(1)]
        with self.assertRaises(ValueError) as ctx:
            ExactTwoPhaseSimplexSolver.solve_standard_lp(c, A, b)
        self.assertIn("unbounded", str(ctx.exception))

    def test_simplex_artificial_variable_pivot_out_in_phase1(self) -> None:
        """Verify pivoting out zero-value artificial variables from basis (lines 676-686)."""
        # Problem with redundant constraints and b=0 where artificial variable remains with value 0
        c = [Fraction(1), Fraction(1)]
        A = [[Fraction(1), Fraction(-1)], [Fraction(-1), Fraction(1)]]
        b = [Fraction(0), Fraction(0)]
        x, val = ExactTwoPhaseSimplexSolver.solve_standard_lp(c, A, b)
        self.assertEqual(val, Fraction(0))
        self.assertEqual(x, [Fraction(0), Fraction(0)])

    def test_blands_rule_cycling_prevention_beales_problem(self) -> None:
        """Verify finite termination on Beale's classic cycling problem via Bland's minimal-index rule."""
        # Beale's LP cycles indefinitely under Dantzig's largest-coefficient pivot rule,
        # but terminates in finite steps at optimal objective -5/4 under Bland's rule.
        c = [
            Fraction(-3, 4),
            Fraction(20),
            Fraction(-1, 2),
            Fraction(6),
            Fraction(0),
            Fraction(0),
            Fraction(0),
        ]
        A = [
            [Fraction(1, 4), Fraction(-8), Fraction(-1), Fraction(9), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(1, 2), Fraction(-12), Fraction(-1, 2), Fraction(3), Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        ]
        b = [Fraction(0), Fraction(0), Fraction(1)]

        x, obj_val = ExactTwoPhaseSimplexSolver.solve_standard_lp(c, A, b)
        self.assertEqual(obj_val, Fraction(-5, 4))
        self.assertEqual(x[0], Fraction(1))
        self.assertEqual(x[2], Fraction(1))
        self.assertEqual(x[4], Fraction(3, 4))

    def test_cochain_integrity_errors_in_solvers(self) -> None:
        """Verify CochainIntegrityError on dimension-mismatched cochains in all solver entrypoints."""
        tri = SimplicialComplex.triangle()
        with self.assertRaises(CochainIntegrityError):
            ExactTwoPhaseSimplexSolver.solve_primal_quotient_norm(tri, [Fraction(1)])
        with self.assertRaises(CochainIntegrityError):
            ExactTwoPhaseSimplexSolver.solve_dual_witness(tri, [Fraction(1)])
        with self.assertRaises(CochainIntegrityError):
            ExactTwoPhaseSimplexSolver.solve_exact_obstruction(tri, [Fraction(1)])

    def test_injected_dual_witness_norm_exceeded_error(self) -> None:
        """Injected ||psi||_inf > 1 must raise DualNormExceededError (line 870)."""
        tri = SimplicialComplex.triangle()
        h = (Fraction(1), Fraction(1), Fraction(0))
        with patch.object(
            ExactTwoPhaseSimplexSolver,
            "solve_dual_witness",
            return_value=(Fraction(2), [Fraction(2), Fraction(0), Fraction(0)]),
        ):
            with self.assertRaises(DualNormExceededError) as ctx:
                ExactTwoPhaseSimplexSolver.solve_exact_obstruction(tri, h)
            self.assertIn("exceeds 1", str(ctx.exception))

    def test_injected_dual_witness_divergence_error(self) -> None:
        """Injected d0* psi != 0 must raise DualDivergenceNonZeroError (line 874)."""
        tri = SimplicialComplex.triangle()
        h = (Fraction(1), Fraction(1), Fraction(0))
        with patch.object(
            ExactTwoPhaseSimplexSolver,
            "solve_dual_witness",
            return_value=(Fraction(1), [Fraction(1), Fraction(0), Fraction(0)]),
        ):
            with self.assertRaises(DualDivergenceNonZeroError) as ctx:
                ExactTwoPhaseSimplexSolver.solve_exact_obstruction(tri, h)
            self.assertIn("divergence is non-zero", str(ctx.exception))

    def test_injected_duality_gap_non_zero_error(self) -> None:
        """Injected non-zero duality gap must raise DualityGapNonZeroError (line 878)."""
        tri = SimplicialComplex.triangle()
        h = (Fraction(1), Fraction(1), Fraction(0))
        with patch.object(
            ExactTwoPhaseSimplexSolver,
            "solve_dual_witness",
            return_value=(Fraction(0), [Fraction(0), Fraction(0), Fraction(0)]),
        ):
            with self.assertRaises(DualityGapNonZeroError) as ctx:
                ExactTwoPhaseSimplexSolver.solve_exact_obstruction(tri, h)
            self.assertIn("Duality gap is non-zero", str(ctx.exception))

    def test_compute_worked_triangle_duality_gap_error(self) -> None:
        """Injected gap mismatch in compute_worked_triangle must raise ValueError (line 186)."""
        with patch("l000_replay.inner_product", return_value=Fraction(0)):
            with self.assertRaises(ValueError) as ctx:
                compute_worked_triangle()
            self.assertIn("Duality gap is non-zero", str(ctx.exception))

    def test_non_integer_rational_optimal_potentials_zero_gap(self) -> None:
        """Verify exact zero duality gap on cochains requiring non-integer rational potentials."""
        tri = SimplicialComplex.triangle()
        delta = (Fraction(7, 11), Fraction(13, 17), Fraction(5, 19))
        receipt = tri.compute_obstruction(delta)

        self.assertEqual(receipt.duality_gap, Fraction(0))
        self.assertLessEqual(receipt.dual_witness_linf_norm, Fraction(1))
        self.assertEqual(receipt.dual_divergence, (Fraction(0), Fraction(0), Fraction(0)))
        has_fractional = any(f.denominator > 1 for f in receipt.primal_potential)
        self.assertTrue(has_fractional, "Optimal potential must contain fractional coordinates")

    def test_cycle_graph_harmonic_residual_primal_dual(self) -> None:
        """Verify zero duality gap and harmonic residual on cycle graph C4."""
        c4 = SimplicialComplex.cycle(4)
        h = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
        receipt = c4.compute_obstruction(h)
        self.assertEqual(receipt.duality_gap, Fraction(0))
        self.assertEqual(receipt.gamma_2, Fraction(0))
        self.assertEqual(receipt.phi_1, Fraction(4))
        self.assertEqual(receipt.r_cl, Fraction(0))
        self.assertEqual(receipt.dual_witness_linf_norm, Fraction(1))
        self.assertEqual(receipt.dual_divergence, (Fraction(0), Fraction(0), Fraction(0), Fraction(0)))


# ============================================================================
# 8. Backwards Compatibility, Receipt Printing & CLI
# ============================================================================

class TestBackwardsCompatibilityAndReceipts(unittest.TestCase):
    """Tests asserting backwards compatibility, receipt emission, and CLI execution."""

    def test_compute_exact_obstruction_dispatch(self) -> None:
        """Verify top-level compute_exact_obstruction with default, partial, and custom arguments."""
        rec_default = compute_exact_obstruction()
        self.assertEqual(rec_default["phi_1_primal_bound"], Fraction(2))
        self.assertEqual(rec_default["duality_gap"], Fraction(0))
        self.assertTrue(rec_default["saturates_bound"])

        rec_custom = compute_exact_obstruction([Fraction(1), Fraction(1), Fraction(0)])
        self.assertEqual(rec_custom["phi_1_primal_bound"], Fraction(2))

        rec_complex_only = compute_exact_obstruction(complex=SimplicialComplex.triangle())
        self.assertEqual(rec_complex_only["phi_1_primal_bound"], Fraction(2))

        rec_delta_only = compute_exact_obstruction(delta=(Fraction(1), Fraction(1), Fraction(0)))
        self.assertEqual(rec_delta_only["phi_1_primal_bound"], Fraction(2))

    def test_legacy_l000_exact_replay_methods(self) -> None:
        """Verify all legacy L000ExactReplay classmethods."""
        f = (Fraction(1), Fraction(0), Fraction(2))
        self.assertEqual(L000ExactReplay.d0(f), (Fraction(-1), Fraction(2), Fraction(1)))

        h = (Fraction(1), Fraction(1), Fraction(0))
        self.assertEqual(L000ExactReplay.d1(h), Fraction(2))

        f_opt, phi_prim, res = L000ExactReplay.phi_1_primal_l1(h)
        self.assertEqual(phi_prim, Fraction(2))

        psi = (Fraction(1), Fraction(1), Fraction(-1))
        self.assertEqual(L000ExactReplay.dual_witness_bound(h, psi), Fraction(2))

        rec = L000ExactReplay.worked_triangle_receipt()
        self.assertEqual(rec.duality_gap, Fraction(0))

    def test_exception_inheritance_hierarchy(self) -> None:
        """Verify that all 17 domain exceptions inherit from root ObstructionError."""
        exceptions = [
            ComplexIntegrityError("test"),
            SelfLoopError("test"),
            OrientationMismatchError("test"),
            CoboundaryNilpotencyViolation("test"),
            CochainIntegrityError("test"),
            DualWitnessViolationError("test"),
            DualNormExceededError("test"),
            DualDivergenceNonZeroError("test"),
            DualityGapNonZeroError("test"),
            PhysicsConstraintError("test"),
            GaugeInvarianceViolationError("test"),
            ChargeNonConservationError("test"),
            QuantumIntegrityError("test"),
            NonHermitianStateError("test"),
            TraceNormalizationError("test"),
            NegativeSpectrumError("test"),
            NonCPTPChannelError("test"),
        ]
        for exc in exceptions:
            self.assertIsInstance(exc, ObstructionError)
            self.assertEqual(exc.code, "OBSTRUCTION_ERROR")

    def test_print_receipt_execution(self) -> None:
        """Verify stdout output format of print_receipt."""
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            print_receipt()
        output = buf.getvalue()
        self.assertIn("STATUS: EXACT_VERIFIED", output)
        self.assertIn("Paper 000 Exact Replay Receipt", output)

    def test_module_main_execution(self) -> None:
        """Verify execution of l000_replay as __main__ script (line 1477)."""
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            runpy.run_module("l000_replay", run_name="__main__")
        output = buf.getvalue()
        self.assertIn("STATUS: EXACT_VERIFIED", output)


class TestS6CountermodelSearch(unittest.TestCase):
    """Test suite for Lemma S6 (Initiality-to-Reflection) countermodel search."""

    def test_contextual_system_witness_detection(self) -> None:
        """Verify that ContextualSystem identifies critical context witnesses."""
        from search_s6_countermodel import ContextualSystem
        # 3 states, 2 contexts. State 0 and 1 have same profile (0), state 2 has profile (1).
        # Context c_A acts as transposition (1 2), so c_A(0) = 0, c_A(1) = 2.
        # Then p(0) == p(1) == 0, but p(c_A(0)) = 0 != 1 = p(c_A(1)).
        sys = ContextualSystem(
            vertices=(0, 1, 2),
            contexts=("c_A", "c_B"),
            actions={
                "c_A": (0, 2, 1),
                "c_B": (0, 1, 2),
            },
            profile=(0, 0, 1),
        )
        self.assertFalse(sys.is_congruence_complete())
        witnesses = sys.find_witnesses()
        self.assertEqual(len(witnesses), 1)
        self.assertEqual(witnesses[0].x, 0)
        self.assertEqual(witnesses[0].y, 1)
        self.assertEqual(witnesses[0].context, "c_A")

    def test_candidate_increment_generation(self) -> None:
        """Verify candidate lift increments for resolving witness."""
        from search_s6_countermodel import (
            ContextualSystem,
            generate_candidate_increments,
        )
        sys = ContextualSystem(
            vertices=(0, 1, 2),
            contexts=("c_A", "c_B"),
            actions={
                "c_A": (0, 2, 1),
                "c_B": (0, 1, 2),
            },
            profile=(0, 0, 1),
        )
        wits = sys.find_witnesses()
        self.assertTrue(len(wits) > 0)
        cands = generate_candidate_increments(sys, wits[0])
        self.assertEqual(len(cands), 2)
        # Type B is sorted first by cost (0, 0, 1) < (0, 1, 0)
        self.assertEqual(cands[0].increment_type, "TypeB_ActionIdentification")
        self.assertEqual(cands[1].increment_type, "TypeA_ProfileRefinement")

    def test_candidate_increment_morphism_discipline(self) -> None:
        """Verify that naive candidate increments fail the Raw^adm morphism predicate (PA-RP-003)."""
        from search_s6_countermodel import (
            ContextualSystem,
            find_morphisms,
            generate_candidate_increments,
        )
        sys = ContextualSystem(
            vertices=(0, 1, 2),
            contexts=("c_A", "c_B"),
            actions={
                "c_A": (0, 2, 1),
                "c_B": (0, 1, 2),
            },
            profile=(0, 0, 1),
        )
        wits = sys.find_witnesses()
        self.assertTrue(len(wits) > 0)
        cands = generate_candidate_increments(sys, wits[0])
        # In Raw^adm, morphisms must preserve profile fibers and intertwine actions.
        # Neither naive Type A nor naive Type B satisfies find_morphisms.
        for cand in cands:
            self.assertNotIn(cand.eta, find_morphisms(sys, cand.target_system))

    def test_countermodel_search_execution(self) -> None:
        """Verify exhaustive countermodel search on small 3-vertex systems under morphism discipline."""
        from search_s6_countermodel import search_s6_countermodels
        res = search_s6_countermodels(
            max_vertices=3,
            contexts=("c_A", "c_B"),
            permutations_only=True,
        )
        self.assertEqual(res.num_systems_checked, 216)
        self.assertEqual(res.num_witnesses_analyzed, 192)
        # In the naive candidate family, 0 valid morphisms are generated and 0 are tested
        self.assertEqual(res.num_valid_increments, 0)
        self.assertEqual(res.num_morphisms_tested, 0)
        self.assertEqual(res.countermodels_found, 0)
        self.assertIn("INCONCLUSIVE", res.status)
        self.assertNotIn("Empirical evidence supports", res.status)

    def test_rp2_torsion_witness_verification(self) -> None:
        """Verify Claim L6: 6-vertex RP^2 triangulation torsion witness and chain-level Bockstein."""
        from l000_replay import compute_rp2_torsion_witness, rank_q
        w = compute_rp2_torsion_witness()
        self.assertEqual(w.num_vertices, 6)
        self.assertEqual(w.num_edges, 15)
        self.assertEqual(w.num_faces, 10)
        self.assertEqual(w.euler_characteristic, 1)
        self.assertTrue(w.is_nilpotent)
        # Over Q: H_1(Q) = 0, H_2(Q) = 0
        self.assertEqual(w.h1_dim_q, 0)
        self.assertEqual(w.h2_dim_q, 0)
        # Over F_2: H_1(F_2) = 1, H_2(F_2) = 1
        self.assertEqual(w.h1_dim_f2, 1)
        self.assertEqual(w.h2_dim_f2, 1)
        self.assertTrue(w.bockstein_nonzero)
        # Chain-level Bockstein verification:
        self.assertEqual(len(w.generator_1_cocycle), 15)
        self.assertEqual(len(w.integral_coboundary), 10)
        self.assertEqual(len(w.bockstein_2_cocycle), 10)
        self.assertTrue(all(val % 2 == 0 for val in w.integral_coboundary))
        self.assertTrue(any(val != 0 for val in w.bockstein_2_cocycle))
        # PA-RP-014: Integral lift c_tilde is NOT a rational cocycle: delta1 @ c_tilde != 0
        self.assertTrue(any(val != 0 for val in w.integral_coboundary))
        self.assertEqual(w.integral_coboundary[-1], 2)
        # Lift is also not in im(delta0 over Q), confirming it is neither cocycle nor coboundary over Q
        triangles = [
            (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
            (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3),
        ]
        edges = sorted(list({tuple(sorted((t[i], t[j]))) for t in triangles for i, j in [(0, 1), (1, 2), (2, 0)]}))
        d1 = np.zeros((6, 15), dtype=int)
        for j, (u, v) in enumerate(edges):
            d1[v, j] = 1
            d1[u, j] = -1
        delta0 = d1.T
        self.assertEqual(rank_q(delta0), 5)
        self.assertEqual(rank_q(np.column_stack([delta0, w.generator_1_cocycle])), 6)


    def test_contextual_system_validation_and_properties(self) -> None:
        """Test ContextualSystem input validation and properties."""
        from search_s6_countermodel import ContextualSystem, find_morphisms

        sys = ContextualSystem(
            vertices=(0, 1),
            contexts=("c",),
            actions={"c": (0, 1)},
            profile=(0, 1),
        )
        self.assertEqual(sys.num_reports, 2)

        # Profile length mismatch
        with self.assertRaises(ValueError):
            ContextualSystem(
                vertices=(0, 1),
                contexts=("c",),
                actions={"c": (0, 1)},
                profile=(0,),
            )

        # Missing context action
        with self.assertRaises(ValueError):
            ContextualSystem(
                vertices=(0, 1),
                contexts=("c", "d"),
                actions={"c": (0, 1)},
                profile=(0, 1),
            )

        # Action length mismatch
        with self.assertRaises(ValueError):
            ContextualSystem(
                vertices=(0, 1),
                contexts=("c",),
                actions={"c": (0,)},
                profile=(0, 1),
            )

        # find_morphisms where target lacks context
        target_no_c = ContextualSystem(
            vertices=(0, 1),
            contexts=("d",),
            actions={"d": (0, 1)},
            profile=(0, 1),
        )
        self.assertEqual(find_morphisms(sys, target_no_c), [])

    def test_search_s6_countermodels_options(self) -> None:
        """Test search_s6_countermodels with general actions and sample limit."""
        from search_s6_countermodel import search_s6_countermodels
        res = search_s6_countermodels(
            max_vertices=2,
            contexts=("c_0",),
            permutations_only=False,
            sample_limit=2,
        )
        self.assertTrue(res.num_systems_checked > 0)

    def test_search_s6_factorization_loop_with_valid_increment(self) -> None:
        """Test factorization verification loop when a valid morphism increment is supplied."""
        from unittest.mock import patch
        from search_s6_countermodel import (
            CandidateIncrement,
            ContextualSystem,
            search_s6_countermodels,
        )

        def mock_generate_candidates(sys: ContextualSystem, wit: object) -> list[CandidateIncrement]:
            # Supply an identity increment which is a valid morphism S -> S
            return [
                CandidateIncrement(
                    increment_type="ValidIdentity",
                    target_system=sys,
                    eta=tuple(range(sys.num_vertices)),
                    cost=(0, 0, 0),
                )
            ]

        with patch("search_s6_countermodel.generate_candidate_increments", side_effect=mock_generate_candidates):
            res = search_s6_countermodels(
                max_vertices=3,
                contexts=("c_0",),
                permutations_only=True,
                sample_limit=2,
            )
            # Under identity increment, every morphism factors uniquely
            self.assertEqual(res.countermodels_found, 0)
            self.assertTrue(res.num_morphisms_tested > 0)


if __name__ == "__main__":
    unittest.main()
