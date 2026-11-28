"""Tests for SP3: Regge Deficit + Ponzano-Regge 6j.

AuthorityEffect: None.
"""

import math
from fractions import Fraction

import pytest

from gr_l1.domain.regge.deficit_hexwall import (
    deficit_angle_2d,
    hexagonal_disk_deficit,
    turning_angle_2d,
    verify_linear_divergence,
)
from gr_l1.domain.regge.ponzano_regge import (
    compute_l1_phase_envelope,
    evaluate_ponzano_regge_asymptotic,
    evaluate_roberts_exterior_convention,
    evaluate_schlafli_path_bound,
    evaluate_semiclassical_regge_phase,
    verify_regge_action_lipschitz_bound,
)
from gr_l1.domain.regge.ponzano_regge_6j import (
    triangle_delta_squared,
    triangle_valid,
    verify_regular_tetrahedron,
    wigner_6j_exact,
    wigner_6j_float,
)


class TestDeficitAngles:
    def test_flat_interior(self):
        assert abs(deficit_angle_2d(6)) < 1e-15

    def test_corner(self):
        assert abs(deficit_angle_2d(2) - 4 * math.pi / 3) < 1e-12

    def test_edge(self):
        assert abs(deficit_angle_2d(3) - math.pi) < 1e-12

    def test_pentagonal(self):
        assert abs(deficit_angle_2d(5) - math.pi / 3) < 1e-12

    def test_heptagonal_negative(self):
        assert deficit_angle_2d(7) < 0


class TestTurningAngles:
    def test_corner_turning(self):
        assert abs(turning_angle_2d(2) - math.pi / 3) < 1e-12

    def test_edge_turning_zero(self):
        assert abs(turning_angle_2d(3)) < 1e-15


class TestHexagonalDisk:
    @pytest.mark.parametrize("R", [1, 2, 3, 4, 5, 10])
    def test_deficit_equals_2pi_plus_6piR(self, R):
        result = hexagonal_disk_deficit(R)
        expected = 2 * math.pi + 6 * math.pi * R
        assert result["deficit_match"], (
            f"R={R}: {result['total_deficit_radians']} != {expected}"
        )

    @pytest.mark.parametrize("R", [1, 2, 3, 4, 5, 10])
    def test_deficit_units_6_plus_18R(self, R):
        result = hexagonal_disk_deficit(R)
        assert result["units_match"], (
            f"R={R}: units {result['total_deficit_units']} != {result['expected_deficit_units']}"
        )

    @pytest.mark.parametrize("R", [1, 2, 3, 4, 5, 10, 50])
    def test_gauss_bonnet_turning_is_2pi(self, R):
        result = hexagonal_disk_deficit(R)
        assert result["gauss_bonnet_is_2pi"], (
            f"R={R}: turning = {result['gauss_bonnet_turning']} != 2π"
        )

    def test_diverges_linearly(self):
        result = verify_linear_divergence()
        assert result["all_slopes_correct"], (
            f"slopes {result['slopes']} != 6π = {result['expected_slope_6pi']}"
        )
        assert result["diverges"]


class TestTriangleInequalities:
    def test_111_valid(self):
        assert triangle_valid(1, 1, 1)

    def test_integer_perimeter(self):
        assert (1 + 1 + 1) == 3

    def test_invalid_triad(self):
        assert not triangle_valid(1, 1, 3)


class TestPonzanoRegge6j:
    def test_regular_tetrahedron_exact(self):
        result = wigner_6j_exact(1, 1, 1, 1, 1, 1)
        assert result == Fraction(1, 6), f"6j = {result} != 1/6"

    def test_verification_audit(self):
        result = verify_regular_tetrahedron()
        assert result["match"]
        assert result["term_z3"] == -24
        assert result["term_z4"] == 120
        assert result["raw_sum"] == 96
        assert result["prefactor"] == Fraction(1, 576)
        assert result["product"] == Fraction(1, 6)

    def test_z_range(self):
        result = verify_regular_tetrahedron()
        assert result["z_range"] == (3, 4)

    def test_trivial_6j_000(self):
        result = wigner_6j_exact(0, 0, 0, 0, 0, 0)
        assert result == Fraction(1, 1), f"{{0 0 0; 0 0 0}} = {result} != 1"

    def test_triangle_inequality_failure(self):
        result = wigner_6j_exact(1, 1, 5, 1, 1, 1)
        assert result == Fraction(0)

    def test_exact_api_refuses_irrational_result(self):
        with pytest.raises(ValueError, match="not rational"):
            wigner_6j_exact(0, 0, 0, 1, 1, 1)

    def test_wigner_6j_exact_rejects_bool_float_and_negative(self):
        for bad in (True, False, 1.5, -1):
            with pytest.raises(ValueError, match="non-negative integer"):
                wigner_6j_exact(bad, 1, 1, 1, 1, 1)  # type: ignore[arg-type]
            with pytest.raises(ValueError, match="non-negative integer"):
                wigner_6j_exact(1, 1, 5, bad, 1, 1)  # type: ignore[arg-type]
            with pytest.raises(ValueError, match="non-negative integer"):
                triangle_valid(bad, 1, 1)  # type: ignore[arg-type]
            with pytest.raises(ValueError, match="non-negative integer"):
                triangle_delta_squared(bad, 1, 1)  # type: ignore[arg-type]

    def test_wigner_6j_float_half_integer_and_asymptotic_roberts_convention(self):
        assert wigner_6j_float(1, 1, 1, 1, 1, 1) == pytest.approx(1.0 / 6.0, abs=1e-12)
        assert wigner_6j_float(0.5, 0.5, 1.0, 0.5, 0.5, 1.0) == pytest.approx(
            1.0 / 6.0, abs=1e-12
        )
        assert wigner_6j_float(1, 1, 5, 1, 1, 1) == 0.0
        with pytest.raises(ValueError, match="not bool"):
            wigner_6j_float(True, 1, 1, 1, 1, 1)

        roberts = evaluate_roberts_exterior_convention()
        j80 = next(row for row in roberts["asymptotic_examples"] if row["j"] == 80)
        assert j80["exterior_plus_pi4_error"] < 2e-5
        assert j80["interior_plus_pi4_error"] > 0.9

        asymp = evaluate_ponzano_regge_asymptotic([20, 20, 20, 20, 20, 20])
        assert asymp["exterior_abs_error"] < 1e-5

        # PR #601 Finding 2: Wigner column swap (j1,j2,j3; j4,j5,j6) -> (j2,j1,j3; j5,j4,j6)
        # must preserve exact tetrahedral volume and exterior asymptotic formula.
        a6j = evaluate_ponzano_regge_asymptotic((10, 12, 14, 16, 18, 20))
        b6j = evaluate_ponzano_regge_asymptotic((12, 10, 14, 18, 16, 20))
        assert a6j["exact_6j"] == pytest.approx(b6j["exact_6j"], abs=1e-15)
        assert a6j["volume"] == pytest.approx(323.898243690244, rel=1e-9)
        assert b6j["volume"] == pytest.approx(a6j["volume"], rel=1e-12)
        assert a6j["exterior_asymptotic"] == pytest.approx(-0.004807916170284, abs=1e-11)
        assert b6j["exterior_asymptotic"] == pytest.approx(
            a6j["exterior_asymptotic"], abs=1e-12
        )

    def test_schlafli_cone_and_geometric_varying_angles(self):
        good1 = [2.5, 2.5, 2.5, 2.5, 2.5, 2.5]
        good2 = [3.5, 2.5, 2.5, 2.5, 2.5, 2.5]
        ok = evaluate_schlafli_path_bound(good1, good2, math.pi)
        assert ok["positive_volume_cone_verified"] is True
        assert ok["path_verification_method"] == "exact_rational_sturm_certificate"

        degenerate = [10.0, 1.0, 1.0, 1.0, 1.0, 1.0]
        with pytest.raises(ValueError):
            evaluate_schlafli_path_bound(good1, degenerate, math.pi)

        # PR #601 Finding 1a: endpoints + {0.25, 0.5, 0.75} pass, but t=0.1 exits cone.
        path_a = [1.14872, 1.40144, 2.70031, 0.54217, 1.94487, 1.42184]
        path_b = [3.05627, 3.09641, 3.17985, 3.06379, 3.6268, 0.62703]
        with pytest.raises(ValueError, match="leaves the Euclidean positive-volume cone"):
            evaluate_schlafli_path_bound(path_a, path_b, math.pi)

        # PR #601 Finding 1b: lexicographic squared lengths (4, 15, 35, 3, 15, 2) give
        # positive Cayley-Menger determinant yet violate Euclidean face triangle inequality.
        bad_sq = [4.0, 15.0, 35.0, 3.0, 15.0, 2.0]
        bad_len = [math.sqrt(s) for s in bad_sq]
        with pytest.raises(ValueError, match="triangle inequality|Euclidean Gram"):
            evaluate_schlafli_path_bound(bad_len, good2, math.pi)

        lip = verify_regge_action_lipschitz_bound(
            [2, 2, 2, 2, 2, 2],
            [3, 2, 2, 2, 2, 2],
            compute_geometric_angles=True,
        )
        assert lip["bound_mode"] == "geometric_varying_angles"
        assert lip["schlafli_pi_bound_holds"] is True

    def test_ponzano_regge_rejects_bool_and_nonfinite_inputs(self):
        valid_spins = [2, 2, 2, 2, 2, 2]
        valid_angles = [1.0, 1.0, 1.0, 1.0, 1.0, 1.0]

        # Signed spins remain permitted in fixed-angle evaluation.
        signed_phase = evaluate_semiclassical_regge_phase(
            [-1, 0, 1, 2, 3, 4], dihedral_angles=valid_angles
        )
        assert signed_phase == pytest.approx(sum((j + 0.5) for j in [-1, 0, 1, 2, 3, 4]))

        bad_scalars: list[object] = [True, False, float("nan"), float("inf"), float("-inf")]
        for bad in bad_scalars:
            bad_spins = [bad, 2, 2, 2, 2, 2]
            bad_angles = [bad, 1.0, 1.0, 1.0, 1.0, 1.0]

            with pytest.raises(ValueError):
                evaluate_semiclassical_regge_phase(bad_spins)  # type: ignore[arg-type]
            with pytest.raises(ValueError):
                evaluate_semiclassical_regge_phase(
                    valid_spins, dihedral_angles=bad_angles  # type: ignore[arg-type]
                )

            with pytest.raises(ValueError):
                compute_l1_phase_envelope(bad_spins)  # type: ignore[arg-type]
            with pytest.raises(ValueError):
                compute_l1_phase_envelope(
                    valid_spins, max_dihedral_angle=bad  # type: ignore[arg-type]
                )

            for geom in (False, True):
                with pytest.raises(ValueError):
                    verify_regge_action_lipschitz_bound(
                        bad_spins, valid_spins, compute_geometric_angles=geom  # type: ignore[arg-type]
                    )
                with pytest.raises(ValueError):
                    verify_regge_action_lipschitz_bound(
                        valid_spins, bad_spins, compute_geometric_angles=geom  # type: ignore[arg-type]
                    )
            with pytest.raises(ValueError):
                verify_regge_action_lipschitz_bound(
                    valid_spins,
                    valid_spins,
                    dihedral_angles=bad_angles,  # type: ignore[arg-type]
                    compute_geometric_angles=False,
                )
