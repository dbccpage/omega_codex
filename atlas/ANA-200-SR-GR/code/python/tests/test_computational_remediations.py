"""Regression tests covering all 10 items from Jeremy H. Carroll's peer review of GR-002.

AuthorityEffect: None.
"""

import math
from fractions import Fraction

import numpy as np
import pytest

from gr_l1.application.regge.wdw_constraint import (
    build_hamiltonian_scalar_constraint,
    build_joint_constraint_system,
    build_total_constraint_cochain,
    compute_barycentric_dual_volumes,
    compute_covariant_momentum_divergence,
    dewitt_supermetric_tetrahedron,
    evaluate_coupled_wdw_system,
    solve_exact_wdw_quotient_checked,
    solve_joint_wdw_constraints,
)
from gr_l1.application.solvers.degree2_dual_witness import Degree2DualCertifiedL1Solver
from gr_l1.application.solvers.dual_witness import DualCertifiedL1Solver
from gr_l1.domain.fences.high_energy import (
    falsify_alpha_fine_structure_wall,
    falsify_dark_sector_analogy,
    falsify_susy_saturation_scale,
)
from gr_l1.domain.geometry.simplex import (
    cayley_menger_volume_sq,
    compute_simplex_dihedral_angles,
    reconstruct_simplex_coordinates,
    regular_simplex_dihedral_angle,
    tetrahedron_dihedral_angle,
)
from gr_l1.domain.regge.bianchi import verify_contracted_bianchi_3d
from gr_l1.domain.regge.cauchy_sandwich import (
    CauchySandwich4Complex,
    build_canonical_3simplex_sandwich,
)
from gr_l1.domain.regge.ponzano_regge import (
    compute_l1_phase_envelope,
    evaluate_semiclassical_regge_phase,
)
from gr_l1.domain.solvers.exact_lp import exact_rational_l1_quotient


class TestItem1HamiltonianBlindSpot:
    """Item 1: Correct the Hamiltonian blind spot in the proposed Wheeler-DeWitt diagnostic."""

    def test_regular_3sphere_hamiltonian_blind_spot_and_joint_resolution(self):
        """Reviewer reproduced example:
        On regular boundary of 4-simplex (3-sphere), all edge lengths 1, zero momentum:
        Each edge belongs to 3 regular tetrahedra, deficit is approx 2.590307.
        The Hamiltonian builder returns approx -10.361228 at every vertex
        (||H_perp||_1 approx 51.806141 across 5 vertices after removing the 2x double-counting).
        In the naive encoding omega = p + d0 H, Phi_{d0}(omega) = 0 because d0 H is in im(d0).
        In the joint direct-sum system C^1 + C^0, Phi_joint = Phi(p) + ||H||_1 > 0.
        """
        vertices = list(range(5))
        edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
        tetrahedra = [
            (0, 1, 2, 3),
            (0, 1, 2, 4),
            (0, 1, 3, 4),
            (0, 2, 3, 4),
            (1, 2, 3, 4),
        ]
        edge_lengths = {e: 1.0 for e in edges}
        p_edge = {e: 0.0 for e in edges}

        theta_tet = regular_simplex_dihedral_angle(3)
        expected_deficit = 2.0 * math.pi - 3.0 * theta_tet
        assert abs(expected_deficit - 2.5903070552) < 1e-6

        H_vertex = build_hamiltonian_scalar_constraint(
            vertices,
            edges,
            tetrahedra,
            edge_lengths,
            p_edge,
            dual_vertex_volume=1.0,
        )
        for v in vertices:
            assert abs(H_vertex[v] - (-10.3612282206)) < 1e-6

        naive_cochain, d0_matrix = build_total_constraint_cochain(
            vertices, edges, p_edge, H_vertex
        )
        solver = DualCertifiedL1Solver(tol=1e-8)
        naive_result = solver.solve(naive_cochain, d0_matrix)
        assert naive_result.is_closed is True
        assert naive_result.primal_obj < 1e-8

        omega_joint, D_joint, H_l1_norm = build_joint_constraint_system(
            vertices, edges, p_edge, H_vertex
        )
        assert abs(H_l1_norm - 5.0 * 10.3612282206) < 1e-4
        joint_result = solve_joint_wdw_constraints(
            vertices, edges, p_edge, H_vertex, tol=1e-8
        )
        assert joint_result["is_closed"] is False
        assert joint_result["hamiltonian_l1_violation"] > 50.0
        assert abs(
            joint_result["joint_quotient_distance"] - joint_result["hamiltonian_l1_violation"]
        ) < 1e-6

    def test_adm_dewitt_supermetric_barycentric_volumes_and_exact_wdw(self):
        from gr_l1.domain.geometry.complex import SimplicialComplex

        edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        unit_lens = {e: 1.0 for e in edges}
        scaled_lens = {e: 2.0 for e in edges}
        v_unit = compute_barycentric_dual_volumes([(0, 1, 2, 3)], unit_lens)
        v_scaled = compute_barycentric_dual_volumes([(0, 1, 2, 3)], scaled_lens)
        assert v_unit.is_ok() and v_scaled.is_ok()
        assert v_scaled.value[0] == pytest.approx(8.0 * v_unit.value[0], rel=1e-12)

        dm = dewitt_supermetric_tetrahedron(unit_lens)
        assert dm.is_ok()
        assert dm.value.signature == (1, 5)
        assert dm.value.has_conformal_negative_mode is True

        s3 = SimplicialComplex(max_dim=3, cells={3: [(0, 1, 2, 3)]})
        mom = {(0, 1, 2, 3): np.diag([1.0, -0.5, 0.25])}
        div_res = compute_covariant_momentum_divergence(s3, unit_lens, mom)
        assert div_res.is_ok() and np.any(div_res.value > 0.0)
        coupled = evaluate_coupled_wdw_system(
            s3, unit_lens, mom, {e: 0.1 for e in edges}
        )
        assert coupled.is_ok() and coupled.value.dirac_bracket_residual >= 0.0

        exact_res = solve_exact_wdw_quotient_checked(
            [Fraction(0), Fraction(0), Fraction(0), Fraction(2), Fraction(-1), Fraction(4)],
            [[-1, 1, 0], [0, -1, 1], [1, 0, -1], [0, 0, 0], [0, 0, 0], [0, 0, 0]],
        )
        assert exact_res.is_ok() and exact_res.value.primal_obj == Fraction(7)

    def test_solve_joint_wdw_constraints_legacy_solver_interface(self, monkeypatch):
        """Older solver versions lacking 'is_certified' attribute must not cause AttributeError."""
        from gr_l1.application.solvers.dual_witness import DualCertifiedL1Solver, L1QuotientResult
        vertices = [0, 1]
        edges = [(0, 1)]
        p_edge = {(0, 1): 0.0}
        H_vertex = {0: 1.0, 1: 2.0}

        class LegacyResult:
            def __init__(self, res: L1QuotientResult):
                self.primal_obj = res.primal_obj
                self.dual_obj = res.dual_obj
                self.duality_gap = res.duality_gap
                self.is_closed = res.is_closed
                self.primal_alpha = res.primal_alpha
                self.primal_residual = res.primal_residual
                self.dual_witness = res.dual_witness
                self.dual_divergence_norm = res.dual_divergence_norm
                self.solver_status = res.solver_status

        orig_solve = DualCertifiedL1Solver.solve
        def mock_solve(self, omega, d0):
            res = orig_solve(self, omega, d0)
            return LegacyResult(res)

        monkeypatch.setattr(DualCertifiedL1Solver, "solve", mock_solve)
        joint_res = solve_joint_wdw_constraints(vertices, edges, p_edge, H_vertex)
        assert "is_certified" in joint_res
        assert joint_res["is_certified"] is True


class TestItem2BianchiDiagnostics:
    """Item 2: Withdraw unrestricted scalar 4D Bianchi theorem and enforce NaN rejection."""

    def test_verify_contracted_bianchi_nan_rejection(self):
        """verify_contracted_bianchi_3d must return is_satisfied=False on NaN deficits."""
        vertex_coords = {
            0: np.array([0.0, 0.0, 0.0]),
            1: np.array([1.0, 0.0, 0.0]),
            2: np.array([0.5, math.sqrt(3.0) / 2.0, 0.0]),
            3: np.array([0.5, math.sqrt(3.0) / 6.0, math.sqrt(2.0 / 3.0)]),
        }
        edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        edge_deficits = {e: float("nan") for e in edges}

        res = verify_contracted_bianchi_3d(vertex_coords, edges, edge_deficits)
        assert res["is_satisfied"] is False
        assert res["authority_effect"] == "None"

    def test_nonregular_4d_simplex_bianchi_counterexample(self):
        """Reviewer counterexample (Jeremy H. Carroll, Sept 2026):
        On boundary of 5-simplex (4-sphere), set all edges to 1 except l_{01} = 1.1.
        Verify that scalar Bianchi flux does not vanish:
        ||d_2 eps||_1 approx 1.956565, ||d_2 eps||_inf approx 0.244571.
        """
        from itertools import combinations

        all_edges = list(combinations(range(6), 2))
        edge_lens = {e: 1.0 for e in all_edges}
        edge_lens[(0, 1)] = 1.1

        all_4simplices = list(combinations(range(6), 5))
        triangles = list(combinations(range(6), 3))
        tetrahedra = list(combinations(range(6), 4))

        tri_dihedrals: dict[tuple[int, int, int], list[float]] = {t: [] for t in triangles}
        for s in all_4simplices:
            dihedrals = compute_simplex_dihedral_angles(s, edge_lens, dim=4)
            for t, th in dihedrals.items():
                tri_dihedrals[t].append(th)

        for t, ths in tri_dihedrals.items():
            assert len(ths) == 3, f"Triangle {t} belongs to {len(ths)} simplices, expected 3"

        deficits = {t: 2.0 * math.pi - sum(ths) for t, ths in tri_dihedrals.items()}

        d2_eps: dict[tuple[int, int, int, int], float] = {}
        for tau in tetrahedra:
            v0, v1, v2, v3 = tau
            val = (
                deficits[(v1, v2, v3)]
                - deficits[(v0, v2, v3)]
                + deficits[(v0, v1, v3)]
                - deficits[(v0, v1, v2)]
            )
            d2_eps[tau] = val

        l1_flux = sum(abs(v) for v in d2_eps.values())
        linf_flux = max(abs(v) for v in d2_eps.values())

        assert abs(l1_flux - 1.9565652080) < 1e-6
        assert abs(linf_flux - 0.2445706510) < 1e-6
        assert abs(d2_eps[(0, 2, 3, 4)] - (-0.2445706510)) < 1e-6
        assert l1_flux > 1.9


class TestItem3ExactRationalLP:
    """Item 3: Make exact results depend on successful exact certificate verification."""

    def test_carroll_denominator_regression_case(self):
        """Reviewer reproduced example:
        omega = [Fraction(1, 1000001)], D = [[-1, 1]].
        True quotient distance is 0: choose alpha = (0, 1/1000001).
        exact_rational_l1_quotient must return exact optimum 0 and is_closed=True.
        """
        omega = [Fraction(1, 1000001)]
        d0 = [[Fraction(-1), Fraction(1)]]

        res = exact_rational_l1_quotient(omega, d0)
        assert res.primal_obj == Fraction(0)
        assert res.dual_obj == Fraction(0)
        assert res.duality_gap == Fraction(0)
        assert res.is_closed is True
        assert res.is_certified is True
        assert res.authority_effect == "None"

        assert res.primal_alpha is not None
        alpha0, alpha1 = res.primal_alpha
        d_alpha = -alpha0 + alpha1
        assert d_alpha == Fraction(1, 1000001)

        d = res.to_dict()
        assert d["is_closed"] is True
        assert d["is_certified"] is True
        assert "primal_alpha" in d

    def test_exact_rational_lp_nonzero_quotient_certificate(self):
        """Non-trivial quotient on oriented cycle: omega = [1, 1, 1], D = cycle incidence."""
        d0 = [
            [Fraction(-1), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(-1), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(-1)],
        ]
        omega = [Fraction(1), Fraction(1), Fraction(1)]
        res = exact_rational_l1_quotient(omega, d0)

        assert res.is_closed is False
        assert res.primal_obj == Fraction(3)
        assert res.dual_obj == Fraction(3)
        assert res.duality_gap == Fraction(0)
        assert res.is_certified is True

        w = res.dual_witness
        for wi in w:
            assert abs(wi) <= Fraction(1)
        for j in range(3):
            col_dot = sum(d0[i][j] * w[i] for i in range(3))
            assert col_dot == Fraction(0)


class TestItem4NumericalZeroAndCertificates:
    """Item 4: Repair numerical zero shortcuts and export certificates in both solvers."""

    def test_small_nonzero_cycle_not_shortcut_to_zero(self):
        """Reviewer cases with tol=10^-10:
        omega = (5e-11)*(1, 1, 1) on oriented 3-edge cycle with incidence D=d0.
        True quotient distance is 1.5e-10.
        Solvers must NOT return 0 / OPTIMAL_ZERO via np.allclose.
        """
        d0 = np.array([
            [-1.0,  1.0,  0.0],
            [ 0.0, -1.0,  1.0],
            [ 1.0,  0.0, -1.0],
        ])
        omega = 5e-11 * np.ones(3, dtype=float)
        solver = DualCertifiedL1Solver(tol=1e-12)
        res = solver.solve(omega, d0)

        assert res.primal_obj > 1e-11
        assert abs(res.primal_obj - 1.5e-10) < 1e-11

        d = res.to_dict()
        assert "primal_alpha" in d
        assert "primal_residual" in d
        assert "dual_witness" in d
        assert "is_certified" in d

    def test_degree2_dual_witness_exports_and_tolerances(self):
        """Degree 2 solver must export primal_beta, primal_residual, dual_witness."""
        d1 = np.array([
            [ 1.0, -1.0,  1.0],
        ])
        omega = np.array([0.5])
        solver = Degree2DualCertifiedL1Solver(tol=1e-10)
        res = solver.solve(omega, d1)
        d = res.to_dict()
        assert "primal_beta" in d
        assert "primal_residual" in d
        assert "dual_witness" in d
        assert "is_certified" in d


class TestItem5PonzanoReggeAsymptotics:
    """Item 5: Separate fixed-angle phase bounds from changing Regge geometry."""

    def test_shifted_vs_unshifted_phase_envelope_conventions(self):
        """Reviewer reproduced values:
        At all spins 1, theta = arccos(1/3):
        evaluate_semiclassical_regge_phase = sum (1 + 0.5) * theta approx 11.07863.
        compute_l1_phase_envelope(include_shift=True) approx 11.07863.
        compute_l1_phase_envelope(include_shift=False) approx 7.38576.
        """
        spins = [1, 1, 1, 1, 1, 1]
        phase = evaluate_semiclassical_regge_phase(spins)
        env_shifted = compute_l1_phase_envelope(spins, include_shift=True)
        env_unshifted = compute_l1_phase_envelope(spins, include_shift=False)

        assert abs(phase - 11.078634) < 1e-5
        assert abs(env_shifted - 11.078634) < 1e-5
        assert abs(env_unshifted - 7.385756) < 1e-5
        assert phase <= env_shifted + 1e-12

    def test_require_geometric_angles_for_irregular_spins(self):
        """When require_geometric_angles=True, non-equal spins without angles raise ValueError."""
        with pytest.raises(ValueError, match="Non-regular spins require explicit"):
            evaluate_semiclassical_regge_phase([1, 2, 2, 2, 2, 2], require_geometric_angles=True)


class TestItem6SimplexGeometryValidation:
    """Item 6: Reject invalid geometry and invalid diagnostic inputs explicitly."""

    def test_unrealizable_tetrahedron_gram_spectrum(self):
        """Reviewer counterexample:
        Tetrahedron with three base edges 1 and three apex edges 0.55.
        Centered Gram spectrum includes -0.023125.
        reconstruct_simplex_coordinates must return None.
        tetrahedron_dihedral_angle must raise ValueError.
        """
        s = {
            (0, 1): 1.0,
            (0, 2): 1.0,
            (1, 2): 1.0,
            (0, 3): 0.55 ** 2,
            (1, 3): 0.55 ** 2,
            (2, 3): 0.55 ** 2,
        }
        mat = np.zeros((4, 4), dtype=float)
        for (i, j), val in s.items():
            mat[i, j] = val
            mat[j, i] = val

        coords = reconstruct_simplex_coordinates(mat, dim=3)
        assert coords is None

        with pytest.raises(ValueError, match="Cannot compute tetrahedron dihedral angle"):
            tetrahedron_dihedral_angle(s, (0, 1))

    def test_scale_invariance_four_simplex_dihedral_angle(self):
        """Reviewer reproduced issue (Jeremy H. Carroll, Sept 2026):
        A regular 4-simplex should have dihedral angle arccos(1/4) ~ 1.3181160717 at every scale.
        Unscaled Gram cutoffs gave:
          scale = 1: correct 1.3181160717
          scale = 10^8: manufactured right angle 1.5707963268
          scale = 10^-8: rejected as singular
        With scale normalization, all scales return the exact dihedral angle arccos(1/4).
        """
        expected_theta = regular_simplex_dihedral_angle(4)
        all_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]

        for scale in [1e-8, 1.0, 1e8]:
            edge_lengths = {e: scale for e in all_edges}
            dihedrals = compute_simplex_dihedral_angles(tuple(range(5)), edge_lengths, dim=4)
            for _hinge, th in dihedrals.items():
                assert abs(th - expected_theta) < 1e-8, (
                    f"Failed at scale {scale}: got {th}, expected {expected_theta}"
                )

    def test_cayley_menger_negative_volume_raises_value_error(self):
        """Negative Cayley-Menger squared volume must raise ValueError instead of clipping to 0."""
        mat = np.array([
            [0.0, 1.0, 1.0, 0.55**2],
            [1.0, 0.0, 1.0, 0.55**2],
            [1.0, 1.0, 0.0, 0.55**2],
            [0.55**2, 0.55**2, 0.55**2, 0.0],
        ])
        with pytest.raises(ValueError, match="Cayley-Menger squared volume is negative"):
            cayley_menger_volume_sq(mat)

    def test_cayley_menger_nonfinite_raises_value_error(self):
        """Non-finite (NaN/Inf) entries must raise ValueError instead of clipping to 0.0."""
        for bad_scalar in (float("nan"), float("inf"), -float("inf")):
            mat_2 = np.array([[0.0, bad_scalar], [bad_scalar, 0.0]])
            with pytest.raises(ValueError, match="finite"):
                cayley_menger_volume_sq(mat_2)
            mat_1 = np.array([[bad_scalar]])
            with pytest.raises(ValueError, match="finite"):
                cayley_menger_volume_sq(mat_1)

    def test_cayley_menger_non_2d_or_non_square_raises_value_error(self):
        """0D, 1D, non-square 2D, 0x0, and bool inputs must raise ValueError; 1x1 returns 0.0."""
        assert cayley_menger_volume_sq(np.array([[0.0]])) == 0.0
        for bad_arr in (
            np.array(1.0),
            np.array([1.0, 2.0]),
            np.zeros((2, 3)),
            np.zeros((0, 0)),
        ):
            with pytest.raises(ValueError, match="2D square matrix"):
                cayley_menger_volume_sq(bad_arr)
        for bool_arr in (
            np.array([[False, True], [True, False]]),
            np.array([[True]]),
        ):
            with pytest.raises(ValueError, match="not bool"):
                cayley_menger_volume_sq(bool_arr)

    def test_tetrahedron_dihedral_angle_rejects_bool_squared_lengths(self):
        """_normalize_tetrahedron_sq_lengths and tetrahedron_dihedral_angle reject bool."""
        from gr_l1.domain.geometry.simplex import _normalize_tetrahedron_sq_lengths

        base = {
            (0, 1): 1.0,
            (0, 2): 1.0,
            (0, 3): 1.0,
            (1, 2): 1.0,
            (1, 3): 1.0,
            (2, 3): 1.0,
        }
        for bad_val in (True, False, np.bool_(True), np.bool_(False)):
            bad_s = dict(base)
            bad_s[(0, 1)] = bad_val  # type: ignore[assignment]
            with pytest.raises(ValueError, match="not bool"):
                _normalize_tetrahedron_sq_lengths(bad_s)
            with pytest.raises(ValueError, match="not bool"):
                tetrahedron_dihedral_angle(bad_s, (0, 1))


class TestItem7CauchySandwichFoliation:
    """Item 7: Narrow Cauchy-sandwich claims and fix vertex copying collisions."""

    def test_disjoint_vertex_mapping_noncontiguous_labels(self):
        """Base vertices {0, 1, 4, 5} must not collide with top vertices."""
        spatial_coords = {
            0: np.array([0.0, 0.0, 0.0]),
            1: np.array([1.0, 0.0, 0.0]),
            4: np.array([0.5, math.sqrt(3.0) / 2.0, 0.0]),
            5: np.array([0.5, math.sqrt(3.0) / 6.0, math.sqrt(2.0 / 3.0)]),
        }
        spatial_tetrahedra = [(0, 1, 4, 5)]
        sandwich = CauchySandwich4Complex(
            spatial_vertices=spatial_coords,
            spatial_tetrahedra=spatial_tetrahedra,
        )
        assert sandwich.num_vertices == 8
        base_set = set(spatial_coords.keys())
        top_set = set(sandwich.top_vertex_map.values())
        assert base_set.isdisjoint(top_set)

    def test_nonuniform_lapse_timelike_tracks_spacelike_slice_failure(self):
        """Reviewer reproduced example:
        Regular unit spatial tetrahedron, zero shift, dt=1, lapses (1, 3, 1, 1).
        has_timelike_tracks() is True.
        Final-slice edge (4, 5) has squared interval -3 < 0 (timelike, not spacelike).
        is_spacelike_slice(1) is False.
        is_cauchy_foliation() is False.
        """
        sandwich = build_canonical_3simplex_sandwich(dt=1.0, lapse_val=1.0, shift_val=0.0)
        sandwich.lapse[0] = 1.0
        sandwich.lapse[1] = 3.0
        sandwich.lapse[2] = 1.0
        sandwich.lapse[3] = 1.0
        sandwich.rebuild_sandwich()

        assert sandwich.has_timelike_tracks() is True
        assert sandwich.is_spacelike_slice(0) is True
        assert sandwich.is_spacelike_slice(1) is False
        assert sandwich.is_cauchy_foliation() is False


class TestItem8HighEnergyQuarantine:
    """Item 8: Reconcile boundary curvature, topology terminology, and quarantine text."""

    def test_quarantine_receipts_authority_none(self):
        """All quarantine receipts declare AuthorityEffect: None and accurate grounds."""
        rec_alpha = falsify_alpha_fine_structure_wall()
        assert "2*pi by discrete Gauss-Bonnet" in rec_alpha.mathematical_proof_of_failure
        assert rec_alpha.authority_effect == "None"

        rec_dark = falsify_dark_sector_analogy()
        assert "unrestricted quotient distance" in rec_dark.mathematical_proof_of_failure
        assert rec_dark.authority_effect == "None"

        rec_susy = falsify_susy_saturation_scale()
        assert "arbitrary" in rec_susy.mathematical_proof_of_failure
        assert rec_susy.authority_effect == "None"


class TestItem11HiggsSusyAndDiagnosticEvidence:
    """Item 11: Make historical Higgs/SUSY and current diagnostic evidence consistent."""

    def test_higgs_certificate_sampling_and_fixed_carrier_homogeneity(self, tmp_path):
        """Higgs certificate JSON reflects exact fixed-carrier quotient homogeneity:
        E(phi) = |phi| along fixed rays (R^2 = 1.0), quartic fit 0.985563.
        """
        import json

        from gr_l1.application.pipelines.higgs_certificate import generate_certificate

        cert_path = tmp_path / "higgs_pure_linear_certificate.json"
        generate_certificate(cert_path)
        assert cert_path.is_file()
        with open(cert_path, "r", encoding="utf-8") as f:
            data = json.load(f)

        assert abs(data["r2_scores"]["r2_linear"] - 1.0) < 1e-6
        assert abs(data["r2_scores"]["r2_quartic"] - 0.985563) < 1e-5
        assert data["authority_effect"] == "None"
        assert "Mexican-hat" in data["verdict"]

    def test_barbero_immirzi_finite_run_mcmc_percentages(self):
        """Barbero-Immirzi header documents verified finite-run MCMC observations and barrier."""
        import gr_l1.domain.fences.barbero_immirzi as bi
        assert "80.94%" in bi.__doc__
        assert "0.004%" in bi.__doc__
        assert "AuthorityEffect: None" in bi.__doc__
        barrier = bi.escape_barrier()
        assert abs(barrier["barrier_to_k8_peak"] - 4.29155) < 1e-3

    def test_gauge_higgs_susy_derivation_historical_ansatz(self):
        """Gauge-Higgs-SUSY derivation declares exploratory historical ansatz and is_valid=False."""
        from gr_l1.infrastructure.legacy_quarantine.gauge_higgs_susy_derivation import (
            run_full_gauge_higgs_susy_derivation,
        )
        result = run_full_gauge_higgs_susy_derivation()
        assert result.authority_effect == "None"
        assert result.is_valid is False
        assert result.classification == "HISTORICAL_EXPLORATORY_ANSATZ"
        assert len(result.witness.payload_hash) == 64
        assert result.witness.payload_hash != "0" * 64


class TestItem12DegreeLiftingAndCoexactUpdate:
    """Item 12: Repair degree lifting and qualify the coexact update's descent claim."""

    def test_c2_to_c3_lift_cell_arities_and_boundary(self):
        """Reviewer reproduced component example:
        On a valid 4-simplex carrier, put value 1 on triangle (0,1,2) and zero on others.
        Higher cells for C^2 -> C^3 lift must be tetrahedra (4 vertices), not 4-simplices.
        Boundary sum on tetrahedra yields raw L1 norm 2.0.
        """
        from gr_l1.domain.geometry.higher_simplex_assembly import (
            SimplexComplex,
            boundary_sum,
            discover_higher_cells_for_lift,
        )
        vertices = tuple(range(5))
        edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
        faces = [(i, j, k) for i in range(5) for j in range(i + 1, 5) for k in range(j + 1, 5)]
        tetrahedra = [
            (i, j, k, m)
            for i in range(5)
            for j in range(i + 1, 5)
            for k in range(j + 1, 5)
            for m in range(k + 1, 5)
        ]
        four_simplices = [(0, 1, 2, 3, 4)]

        complex_4s = SimplexComplex(
            vertices=list(vertices),
            cells={
                0: [(v,) for v in vertices],
                1: edges,
                2: faces,
                3: tetrahedra,
                4: four_simplices,
            },
        )

        higher_cells, kind = discover_higher_cells_for_lift(complex_4s, from_degree=2)
        assert kind == "tetrahedra"
        assert len(higher_cells) == 5
        for cell in higher_cells:
            assert len(cell) == 4

        face_values = {f: (1.0 if f == (0, 1, 2) else 0.0) for f in faces}

        higher_cochain = {cell: boundary_sum(cell, face_values) for cell in higher_cells}
        raw_l1 = sum(abs(v) for v in higher_cochain.values())
        assert abs(raw_l1 - 2.0) < 1e-9

    def test_five_triangle_shared_edge_coexact_update(self):
        """Reviewer reproduced example:
        Five triangles sharing an edge (0,1) with value 1, remaining edges 0.
        Executing coexact_curl records that curl increases from 5 to 20/3,
        and records curl_mass_canceled = 0.0 rather than claiming 5 was canceled.
        """
        from gr_l1.application.ddc.engine import DDCEngine, Network

        nodes = list(range(7))
        edges = [(0, 1)] + [(0, i) for i in range(2, 7)] + [(1, i) for i in range(2, 7)]
        faces = [(0, 1, i) for i in range(2, 7)]
        net = Network(nodes=nodes, edges=edges, faces=faces)

        edge_values = {e: (1.0 if e == (0, 1) else 0.0) for e in edges}
        engine = DDCEngine(network=net)
        found_cert = engine.run_foundation(edge_values)
        step_cert, residuals = engine.step(move_type="coexact_curl")

        assert abs(found_cert.gamma2 - 5.0) < 1e-6
        assert abs(residuals[1] - 20.0 / 3.0) < 1e-6
        assert step_cert.loss_ledger["delta_gamma2"] > 0.0
        assert step_cert.loss_ledger["curl_mass_canceled"] == 0.0

    def test_lp_failure_upper_bound_propagation(self):
        """When LP solver fails, evaluate_residual flags result as an uncertified upper bound."""
        from gr_l1.application.solvers.degree_generic_residual import (
            _solve_l1_linear_system,
            evaluate_residual,
        )
        from gr_l1.domain.geometry.higher_simplex_assembly import SimplexComplex

        x, res, norm, success = _solve_l1_linear_system(
            np.zeros((3, 0)), np.array([1.0, 2.0, 3.0])
        )
        assert success is True
        assert abs(norm - 6.0) < 1e-9

        sc = SimplexComplex(vertices=[0, 1], cells={0: [(0,), (1,)], 1: [(0, 1)]})
        report = evaluate_residual(sc, degree=1, cochain={(0, 1): 1.5})
        assert report.is_certified is False
        assert report.lp_success is True

    def test_evaluate_residual_rejects_unknown_method(self):
        """evaluate_residual and wrappers must reject unknown methods on any complex."""
        from gr_l1.application.solvers.degree_generic_residual import (
            evaluate_residual,
            evaluate_residual_on_network,
            residual_triple_for_lift,
        )
        from gr_l1.domain.cochain.network import Network
        from gr_l1.domain.geometry.higher_simplex_assembly import SimplexComplex

        sc_nonempty = SimplexComplex(
            vertices=[0, 1, 2],
            cells={0: [(0,), (1,), (2,)], 1: [(0, 1), (1, 2), (0, 2)]},
        )
        sc_empty = SimplexComplex(vertices=[], cells={0: [], 1: []})
        net = Network(nodes=(0, 1, 2), edges=((0, 1), (1, 2), (0, 2)))
        cochain = {(0, 1): 1.0, (1, 2): -1.0, (0, 2): 0.0}

        for bad_method in ("l1", "bogus"):
            with pytest.raises(ValueError, match="Unknown method"):
                evaluate_residual(sc_nonempty, degree=1, cochain=cochain, method=bad_method)
            with pytest.raises(ValueError, match="Unknown method"):
                evaluate_residual(sc_empty, degree=1, cochain={}, method=bad_method)
            with pytest.raises(ValueError, match="Unknown method"):
                evaluate_residual_on_network(
                    net, degree=1, cochain_values=cochain, method=bad_method
                )
            with pytest.raises(ValueError, match="Unknown method"):
                residual_triple_for_lift(net, degree=1, cochain_values=cochain, method=bad_method)

    def test_evaluate_residual_rejects_nonfinite_and_bool_cochains(self):
        """Non-finite (NaN/Inf) and bool cochain values must fail closed across all degrees."""
        from gr_l1.application.solvers.degree_generic_residual import (
            _solve_l1_linear_system,
            evaluate_residual,
            evaluate_residual_on_network,
            residual_triple_for_lift,
        )
        from gr_l1.domain.cochain.network import Network
        from gr_l1.domain.geometry.higher_simplex_assembly import SimplexComplex

        sc_nonempty = SimplexComplex(
            vertices=[0, 1, 2],
            cells={0: [(0,), (1,), (2,)], 1: [(0, 1), (1, 2), (0, 2)]},
        )
        sc_empty = SimplexComplex(vertices=[], cells={0: [], 1: []})
        net_nonempty = Network(nodes=(0, 1, 2), edges=((0, 1), (1, 2), (0, 2)))
        net_empty = Network(nodes=(), edges=())

        for bad_val in (float("nan"), float("inf"), -float("inf"), True, False):
            with pytest.raises(ValueError, match="finite"):
                evaluate_residual(sc_nonempty, degree=0, cochain={(0,): bad_val})
            with pytest.raises(ValueError, match="finite"):
                evaluate_residual(sc_nonempty, degree=1, cochain={(0, 1): bad_val})
            with pytest.raises(ValueError, match="finite"):
                evaluate_residual(sc_empty, degree=1, cochain={(0, 1): bad_val})
            for net in (net_nonempty, net_empty):
                with pytest.raises(ValueError, match="finite"):
                    evaluate_residual_on_network(net, degree=0, cochain_values={(0,): bad_val})
                with pytest.raises(ValueError, match="finite"):
                    evaluate_residual_on_network(net, degree=1, cochain_values={(0, 1): bad_val})
                with pytest.raises(ValueError, match="finite"):
                    residual_triple_for_lift(net, degree=1, cochain_values={(0, 1): bad_val})

        for bad_a, bad_b in (
            (np.zeros((2, 0)), np.array([float("nan"), 1.0])),
            (np.zeros((0, 2)), np.array([float("inf")])),
            (np.array([[float("nan")]]), np.array([1.0])),
            (np.zeros((1, 0)), np.array([True])),
        ):
            with pytest.raises(ValueError, match="finite"):
                _solve_l1_linear_system(bad_a, bad_b)

        for bad_tol in (
            float("nan"),
            float("inf"),
            -float("inf"),
            -1e-6,
            True,
            False,
            np.bool_(True),
        ):
            with pytest.raises(ValueError, match="tol"):
                evaluate_residual(sc_nonempty, degree=1, cochain={(0, 1): 1.0}, tol=bad_tol)
            with pytest.raises(ValueError, match="tol"):
                evaluate_residual_on_network(
                    net_nonempty, degree=1, cochain_values={(0, 1): 1.0}, tol=bad_tol
                )

    def test_solve_phi_rejects_bool_and_handles_empty_complex(self):
        """phi_l1_lp.solve_phi must reject bool/nonfinite arrays and certify m == 0 cleanly."""
        from gr_l1.application.solvers.phi_l1_lp import solve_phi

        B_ok = np.array([[1.0], [-1.0]])
        omega_ok = np.array([1.0, -1.0])
        for bad_b in (
            np.array([[True], [False]]),
            np.array([[True], [1.0]], dtype=object),
            np.array([[np.bool_(False)], [1.0]], dtype=object),
            np.array([[float("nan")], [1.0]]),
        ):
            with pytest.raises(ValueError, match="finite"):
                solve_phi(bad_b, omega_ok)
        for bad_omega in (
            np.array([True, False]),
            np.array([True, 1.0], dtype=object),
            np.array([np.bool_(True), 1.0], dtype=object),
            np.array([float("inf"), 1.0]),
        ):
            with pytest.raises(ValueError, match="finite"):
                solve_phi(B_ok, bad_omega)
        for bad_w in (
            np.array([True, False]),
            np.array([np.bool_(True), 1.0], dtype=object),
            np.array([float("nan"), 1.0]),
            np.array([-1.0, 1.0]),
        ):
            with pytest.raises(ValueError, match="finite"):
                solve_phi(B_ok, omega_ok, weights=bad_w)

        for cols, w in ((0, None), (3, None), (2, np.zeros(0, dtype=float))):
            f_star, h1, cert = solve_phi(np.zeros((0, cols)), np.zeros(0), weights=w)
            assert f_star.shape == (cols,)
            assert np.all(f_star == 0.0)
            assert h1.shape == (0,)
            assert cert.phi1 == 0.0
            assert cert.dual_value == 0.0
            assert cert.verify() is True

    def test_solve_dual_rejects_bool_nonfinite_negative_weights_and_handles_empty(self):
        """phi_l1_lp.solve_dual must enforce _validate_phi_inputs and return empty for m == 0."""
        from gr_l1.application.solvers.phi_l1_lp import solve_dual

        B_ok = np.array([[1.0], [-1.0]])
        h1_ok = np.array([1.0, 1.0])
        for bad_b in (
            np.array([[True], [False]]),
            np.array([[True], [1.0]], dtype=object),
            np.array([[np.bool_(False)], [1.0]], dtype=object),
            [True, False],
            np.array([[float("nan")], [1.0]]),
        ):
            with pytest.raises(ValueError):
                solve_dual(bad_b, h1_ok)  # type: ignore[arg-type]
        for bad_h1 in (
            np.array([True, False]),
            np.array([True, 1.0], dtype=object),
            np.array([np.bool_(True), 1.0], dtype=object),
            [True, 1.0],
            np.array([float("inf"), 1.0]),
            np.array([float("-inf"), 1.0]),
        ):
            with pytest.raises(ValueError):
                solve_dual(B_ok, bad_h1)  # type: ignore[arg-type]
        for bad_w in (
            np.array([True, False]),
            np.array([np.bool_(True), 1.0], dtype=object),
            np.array([float("nan"), 1.0]),
            np.array([-1.0, 1.0]),
        ):
            with pytest.raises(ValueError):
                solve_dual(B_ok, h1_ok, weights=bad_w)

        for cols, w in ((0, None), (2, None), (2, np.zeros(0, dtype=float))):
            phi = solve_dual(np.zeros((0, cols)), np.zeros(0), weights=w)
            assert phi.shape == (0,)
            assert phi.dtype == np.float64

        phi_ok = solve_dual(B_ok, h1_ok)
        assert phi_ok.shape == (2,)
        assert np.allclose(B_ok.T @ phi_ok, 0.0, atol=1e-9)

    def test_dual_witness_and_certificate_reject_bool_tolerances_and_arrays(self):
        """Dual witness solvers and DivergenceFreeDual/PhiCertificate reject np.bool_."""
        from gr_l1.application.solvers.degree2_dual_witness import (
            compute_degree2_l1_quotient_with_dual_witness,
            verify_degree2_primal_dual_witness,
        )
        from gr_l1.application.solvers.dual_witness import (
            compute_l1_quotient_with_dual_witness,
            verify_primal_dual_witness,
        )
        from gr_l1.application.solvers.phi_l1_lp import solve_phi
        from gr_l1.domain.cochain.dual_certificate import (
            DivergenceFreeDual,
            verify_exact_dual_witness,
        )
        from gr_l1.domain.result import Err

        d_mat = np.array([[1.0], [-1.0]])
        omega_unclosed = np.array([1.0, 0.0])
        alpha_ok = np.array([0.5])
        w_ok = np.array([0.5, 0.5])

        for bad_tol in (True, False, np.bool_(True), np.bool_(False)):
            with pytest.raises(ValueError, match="tol"):
                compute_l1_quotient_with_dual_witness(omega_unclosed, d_mat, tol=bad_tol)
            with pytest.raises(ValueError, match="tol"):
                compute_degree2_l1_quotient_with_dual_witness(
                    omega_unclosed, d_mat, tol=bad_tol
                )
            assert (
                verify_primal_dual_witness(omega_unclosed, d_mat, alpha_ok, w_ok, tol=bad_tol)
                is False
            )
            assert (
                verify_degree2_primal_dual_witness(
                    omega_unclosed, d_mat, alpha_ok, w_ok, tol=bad_tol
                )
                is False
            )
            res = DivergenceFreeDual.try_create(d_mat, w_ok, tol=bad_tol)
            assert isinstance(res, Err) and res.is_refusal()
            assert res.error.code == "INVALID_TOLERANCE"

        dual_ok = DivergenceFreeDual.create(d_mat, w_ok)
        assert dual_ok.is_feasible(d_mat, tol=np.bool_(True)) is False  # type: ignore[arg-type]
        assert dual_ok.is_feasible(np.array([[True], [False]])) is False

        _, _, cert = solve_phi(d_mat, omega_unclosed)
        assert cert.verify(tol=np.bool_(True)) is False  # type: ignore[arg-type]
        assert cert.verify(tol=np.bool_(False)) is False  # type: ignore[arg-type]

        for bad_arr in (
            np.array([True, False]),
            np.array([np.bool_(True), False]),
            np.array([True, 1.0], dtype=object),
            np.array([np.bool_(True), 1.0], dtype=object),
            [True, 1.0],
        ):
            with pytest.raises(ValueError, match="not bool"):
                compute_l1_quotient_with_dual_witness(bad_arr, d_mat)  # type: ignore[arg-type]
            with pytest.raises(ValueError, match="not bool"):
                compute_degree2_l1_quotient_with_dual_witness(
                    bad_arr, d_mat  # type: ignore[arg-type]
                )
            with pytest.raises(ValueError, match="not bool"):
                compute_l1_quotient_with_dual_witness(
                    omega_unclosed, d_mat, weights=bad_arr  # type: ignore[arg-type]
                )
            assert (
                verify_primal_dual_witness(
                    bad_arr, d_mat, alpha_ok, w_ok  # type: ignore[arg-type]
                )
                is False
            )
            res_arr = DivergenceFreeDual.try_create(d_mat, bad_arr)  # type: ignore[arg-type]
            assert isinstance(res_arr, Err) and res_arr.is_refusal()
            res_w = DivergenceFreeDual.try_create(
                d_mat, w_ok, weights=bad_arr  # type: ignore[arg-type]
            )
            assert isinstance(res_w, Err) and res_w.is_refusal()

        for bad_b in (
            np.array([[True], [False]]),
            np.array([[np.bool_(True)], [1.0]], dtype=object),
        ):
            with pytest.raises(ValueError, match="not bool"):
                compute_l1_quotient_with_dual_witness(omega_unclosed, bad_b)
            res_b = DivergenceFreeDual.try_create(bad_b, w_ok)
            assert isinstance(res_b, Err) and res_b.is_refusal()

        ex_res = verify_exact_dual_witness([[1], [-1]], [np.bool_(True), 0])
        assert isinstance(ex_res, Err) and ex_res.is_refusal()
        assert ex_res.error.code == "BOOLEAN_SCALAR"

    def test_solver_cascade_receipt_is_solved_consistency_checks(self):
        """Reviewer reproduced issue:
        SolverCascadeReceipt.is_solved() must reject:
        - terminal_status='AUTHORIZATION_EXHAUSTED'
        - residual triple (0, 1, 0) even if final_residual_size is 0
        - admitted_complex_verified=False
        - unfulfilled prior_degree_obligations
        """
        from gr_l1.application.ddc.cascade_solver import SolverCascadeReceipt

        r_auth = SolverCascadeReceipt(
            carrier_nodes=4,
            carrier_edges=5,
            initial_residual_size=1.0,
            final_residual_size=0.0,
            stages_executed=["S1"],
            degree_window_reached=1,
            terminal_status="AUTHORIZATION_EXHAUSTED",
            final_residual_triple=(0.0, 0.0, 0.0),
            admitted_complex_verified=True,
        )
        assert r_auth.is_solved() is False

        r_triple = SolverCascadeReceipt(
            carrier_nodes=4,
            carrier_edges=5,
            initial_residual_size=1.0,
            final_residual_size=0.0,
            stages_executed=["S1"],
            degree_window_reached=1,
            terminal_status="Exact",
            final_residual_triple=(0.0, 1.0, 0.0),
            admitted_complex_verified=True,
        )
        assert r_triple.is_solved() is False

        r_unver = SolverCascadeReceipt(
            carrier_nodes=4,
            carrier_edges=5,
            initial_residual_size=1.0,
            final_residual_size=0.0,
            stages_executed=["S1"],
            degree_window_reached=1,
            terminal_status="Exact",
            final_residual_triple=(0.0, 0.0, 0.0),
            admitted_complex_verified=False,
        )
        assert r_unver.is_solved() is False

        r_prior = SolverCascadeReceipt(
            carrier_nodes=4,
            carrier_edges=5,
            initial_residual_size=1.0,
            final_residual_size=0.0,
            stages_executed=["S1"],
            degree_window_reached=1,
            terminal_status="Exact",
            final_residual_triple=(0.0, 0.0, 0.0),
            admitted_complex_verified=True,
            prior_degree_obligations={0: 0.5},
        )
        assert r_prior.is_solved() is False

        r_valid = SolverCascadeReceipt(
            carrier_nodes=4,
            carrier_edges=5,
            initial_residual_size=1.0,
            final_residual_size=0.0,
            stages_executed=["S1"],
            degree_window_reached=1,
            terminal_status="Exact",
            final_residual_triple=(0.0, 0.0, 0.0),
            admitted_complex_verified=True,
            prior_degree_obligations={},
        )
        assert r_valid.is_solved() is True


class TestItem13ReceiptsAndTracePortability:
    """Item 13: Make state receipts unambiguous and trace generation portable."""

    def test_fingerprinted_bag_collision_resistance(self):
        """Reviewer reproduced example:
        Distinct bags with name N and data {'a':'bc'} vs {'ab':'c'} must NOT collide.
        """
        from gr_l1.application.pipelines.certified import FingerprintedBag

        bag1 = FingerprintedBag.from_mapping(name="N", data={"a": "bc"})
        bag2 = FingerprintedBag.from_mapping(name="N", data={"ab": "c"})

        assert bag1.fingerprint() != bag2.fingerprint()

    def test_trace_recorder_shallow_path_portability(self, tmp_path):
        """Trace recorders must not raise IndexError on shallow directory depths."""
        from gr_l1.infrastructure.trace_recorder import DDCTraceRecorder, DescentTraceRecorder

        rec1 = DDCTraceRecorder(trace_dir=str(tmp_path / "t1"))
        assert rec1.trace_dir.is_dir()

        rec2 = DescentTraceRecorder(trace_dir=str(tmp_path / "t2"))
        assert rec2.trace_dir.is_dir()


class TestItem14MonteCarloSamplingAndEquilibrium:
    """Item 14: Replace sampling-budget 'equilibrium certificate' with accurately scoped result."""

    def test_analytical_boltzmann_reference_distribution(self):
        """Analytical Boltzmann distribution has p(6) ~ 0.8095177985 at beta=1, gamma=0.274066."""
        from gr_l1.domain.regge.monte_carlo import analytical_boltzmann_distribution
        p = analytical_boltzmann_distribution(beta=1.0, immirzi_gamma=0.274066)
        assert abs(p[6] - 0.8095177985) < 1e-8
        assert abs(sum(p.values()) - 1.0) < 1e-12

    def test_regge_monte_carlo_budget_heuristic_and_tv_distance(self):
        """Simulation exports budget heuristic and non-negative total variation distance."""
        from gr_l1.domain.regge.monte_carlo import run_regge_monte_carlo_simulation
        res = run_regge_monte_carlo_simulation(n_hinges=10, n_steps=50, beta=1.0, seed=42)
        assert res["budget_heuristic_reached"] is True
        assert res["total_variation_distance"] >= 0.0
        assert "analytical_distribution" in res
        assert "empirical_distribution" in res
        assert "total_action" in res

    def test_regge_adapter_sampling_receipt_and_nonnegative_residual_mass(self):
        """Reviewer reproduced example:
        1,000 hinges, 3,000 steps, beta=1, seed 42:
        Total action is negative (~ -2522.45), but residual_mass must NOT be negative.
        Residual mass represents non-negative L1 TV distance.
        Certificate type is MONTE_CARLO_SAMPLING_RECEIPT, certifying recorded data identity.
        """
        from gr_l1.domain.regge.monte_carlo import ReggeMonteCarloSolverAdapter, SolverInput
        adapter = ReggeMonteCarloSolverAdapter()
        output = adapter.solve(
            SolverInput(
                problem_id="mc-budget-test",
                data={"n_hinges": 1000, "n_steps": 3000, "beta": 1.0, "seed": 42},
            )
        )
        assert output.residual_mass >= 0.0
        assert output.certificate.certificate_type == "MONTE_CARLO_SAMPLING_RECEIPT"
        assert output.metadata["total_action"] < -2000.0
        assert abs(output.metadata["total_action"] - (-2522.45383)) < 5.0
