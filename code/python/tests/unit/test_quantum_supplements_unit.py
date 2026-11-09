"""Unit tests for Quantum Supplements (Wave 3).

AuthorityEffect: None; exact rational quantum mechanics.
"""

from dataclasses import replace
from fractions import Fraction
import pytest

from wdp.core import GaussianRational, RefusalCode
from wdp.quantum_supplements import (
    compute_helstrom_bound,
    verify_helstrom_certificate,
    schatten_1_norm_hermitian,
    verify_orthogonal_additivity,
    verify_cptp_contractivity,
    spectral_projector_difference,
    verify_davis_kahan_bound,
    evaluate_born_difference,
    verify_readout_nonselection,
    pythagorean_unitary_2x2,
    check_ray_reachability,
    discrete_unitary_orbit,
    construct_entanglement_witness,
    verify_entanglement_witness,
    phase_pigeonhole_conflict,
    holevo_difference_bounds,
)


def test_helstrom_bound_orthogonal_states():
    # |0><0| and |1><1|
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))

    res = compute_helstrom_bound(rho, sigma, Fraction(1, 2))
    assert res.is_ok
    cert = res.value
    assert cert.p_succ == Fraction(1, 1)  # exactly distinguishable
    assert cert.trace_distance == Fraction(1, 1)

    v_res = verify_helstrom_certificate(cert)
    assert v_res.is_ok
    assert v_res.value is True


def test_helstrom_bound_identical_states():
    # |0><0| and |0><0|
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))
    sigma = ((one, zero), (zero, zero))

    res = compute_helstrom_bound(rho, sigma, Fraction(1, 2))
    assert res.is_ok
    cert = res.value
    assert cert.p_succ == Fraction(1, 2)  # random guessing
    assert cert.trace_distance == Fraction(0, 1)


def test_helstrom_unequal_priors_nondiagonal_states_with_diagonal_delta():
    """Recurrence test for Finding 6:
    When p = 1/3, rho = [[1/2, 1/2], [1/2, 1/2]], sigma = [[1/2, 1/4], [1/4, 1/2]],
    Delta = p*rho - (1-p)*sigma = diag(-1/6, -1/6) is diagonal,
    but rho - sigma = [[0, 1/4], [1/4, 0]] is non-diagonal with trace distance 1/4.
    """
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    quarter = GaussianRational.from_parts(Fraction(1, 4), 0)
    rho = ((half, half), (half, half))
    sigma = ((half, quarter), (quarter, half))

    res = compute_helstrom_bound(rho, sigma, Fraction(1, 3))
    assert res.is_ok
    cert = res.value
    assert cert.trace_distance == Fraction(1, 4)
    assert cert.p_succ == Fraction(2, 3)

    v_res = verify_helstrom_certificate(cert)
    assert v_res.is_ok and v_res.value is True

    # Tampered trace distance 0 must be refused
    bad_cert = replace(cert, trace_distance=Fraction(0, 1))
    v_bad = verify_helstrom_certificate(bad_cert)
    assert not v_bad.is_ok
    assert v_bad.code == RefusalCode.CERTIFICATE_MISMATCH


def test_orthogonal_additivity_schatten1():
    # Diagonal projectors P1 = |0><0|, P2 = |1><1|
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    p1 = ((one, zero), (zero, zero))
    p2 = ((zero, zero), (zero, one))

    res = verify_orthogonal_additivity(p1, p2)
    assert res.is_ok
    report = res.value
    assert report.orthogonal is True
    assert report.additive_schatten1 is True
    # ||P1 + P2||_2^2 = 2, so ||P1+P2||_2 != 1 + 1 = 2
    assert report.schatten2_additive is False


def test_cptp_contractivity_bit_flip():
    # Kraus ops for identity channel
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    i_kraus = ((one, zero), (zero, one))

    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))

    res = verify_cptp_contractivity(rho, sigma, [i_kraus])
    assert res.is_ok
    assert res.value.contractive is True
    assert res.value.output_dist == res.value.input_dist


def test_davis_kahan_bound():
    # Diagonal Hamiltonians H1 = diag(1, 0), H2 = diag(1, 1/10)
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    tenth = GaussianRational.from_parts(Fraction(1, 10), 0)

    h1 = ((one, zero), (zero, zero))
    h2 = ((one, zero), (zero, tenth))
    p1 = ((one, zero), (zero, zero))
    p2 = ((one, zero), (zero, zero))

    res = verify_davis_kahan_bound(h1, h2, p1, p2, gap=Fraction(1, 2))
    assert res.is_ok
    assert res.value is True


def test_born_difference_bound():
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))
    effect = ((one, zero), (zero, zero))

    res = evaluate_born_difference(rho, sigma, effect)
    assert res.is_ok
    rep = res.value
    assert rep.diff == Fraction(1, 1)
    assert rep.trace_distance_bound == Fraction(1, 1)
    assert rep.satisfies_bound is True


def test_readout_nonselection():
    # Amplitudes (1, 1) -> sum |z|^2 = 2, R2 = 1, R4 = (1+1)/(4) = 1/2 != 1
    amps = (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(1, 0))
    res = verify_readout_nonselection(amps)
    assert res.is_ok
    witness = res.value
    assert witness.is_r2_unit is True
    assert witness.r4_value == Fraction(1, 2)
    assert witness.r4_differs is True


def test_pythagorean_unitary_and_reachability():
    # 3-4-5 triangle
    res_u = pythagorean_unitary_2x2(3, 4, 5)
    assert res_u.is_ok
    u = res_u.value

    # Orbit starting from (1, 0)
    state = (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(0, 0))
    res_orbit = discrete_unitary_orbit(u, state, 2)
    assert res_orbit.is_ok
    assert len(res_orbit.value) == 3

    # Ray reachability for ratio 5/1 (5 = 1 mod 4 prime)
    v1 = (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(2, 0))  # norm_sq = 5
    v2 = (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(0, 0))  # norm_sq = 1
    res_reach = check_ray_reachability(v1, v2)
    assert res_reach.is_ok
    assert res_reach.value.reachable is True


def test_pythagorean_rotation_maps_5_0_to_3_4_and_lean_correspondence():
    """Verify U = (1/5)[[3, -4], [4, 3]] maps (5, 0) -> (3, 4) in Python and matches
    RationalUnitaryReachability.lean (Finding 2 regression guard).
    """
    import json
    from pathlib import Path

    res_u = pythagorean_unitary_2x2(3, 4, 5)
    assert res_u.is_ok
    u = res_u.value

    f_vec = (GaussianRational.from_parts(5, 0), GaussianRational.from_parts(0, 0))
    v_vec = (GaussianRational.from_parts(3, 0), GaussianRational.from_parts(4, 0))

    res_orbit = discrete_unitary_orbit(u, f_vec, 1)
    assert res_orbit.is_ok
    assert res_orbit.value[1] == v_vec

    res_reach = check_ray_reachability(f_vec, v_vec)
    assert res_reach.is_ok
    assert res_reach.value.reachable is True
    assert res_reach.value.norm_sq_1 == Fraction(25, 1)
    assert res_reach.value.norm_sq_2 == Fraction(25, 1)
    assert res_reach.value.ratio_sq == Fraction(1, 1)

    repo_root = Path(__file__).resolve().parents[4]
    lean_file = repo_root / "lean4" / "WitnessedDifference" / "RationalUnitaryReachability.lean"
    receipt_file = repo_root / "docs" / "wdp_rational_unitary_reachability_verification.json"

    lean_text = lean_file.read_text(encoding="utf-8")
    receipt = json.loads(receipt_file.read_text(encoding="utf-8"))

    assert receipt["verified"] is True
    assert "Classical.choice" not in receipt["allowed_axioms"]
    for thm in (
        "gdivide_self",
        "equal_norm_unitary",
        "ray_reachable_iff_gaussian_norm",
        "reachability_from_two_squares",
        "pythagorean_rotation_maps_5_0_to_3_4",
    ):
        assert thm in receipt["dependencies"]
        assert "Classical.choice" not in receipt["dependencies"][thm]

    assert "RayReachable F f g ↔ ∃ a : GaussianRat, gnorm a = F.form f f / F.form g g" in lean_text
    assert "RayReachable F f g ↔ RationalNormParity (F.form f f / F.form g g)" in lean_text
    assert "gnorm (hermitian F (vadd f (vneg v)) f) = 1" not in lean_text


def test_entanglement_witness_bell_state():
    # Bell state |phi+> = (|00> + |11>)/sqrt(2)
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    zero = GaussianRational.from_parts(0, 0)
    bell_rho = (
        (half, zero, zero, half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (half, zero, zero, half),
    )

    res_w = construct_entanglement_witness(bell_rho, 2, 2)
    assert res_w.is_ok
    cert = res_w.value
    assert cert.is_entangled is True
    assert cert.entangled_value < 0

    v_res = verify_entanglement_witness(bell_rho, cert.witness_w, 2, 2)
    assert v_res.is_ok
    assert v_res.value is True


def test_entanglement_witness_all_bell_states():
    """Verify construct_entanglement_witness detects all 4 Bell states with exact eigenvalue -1/2."""
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    neg_half = GaussianRational.from_parts(Fraction(-1, 2), 0)
    zero = GaussianRational.from_parts(0, 0)

    bell_states = {
        "phi+": (
            (half, zero, zero, half),
            (zero, zero, zero, zero),
            (zero, zero, zero, zero),
            (half, zero, zero, half),
        ),
        "phi-": (
            (half, zero, zero, neg_half),
            (zero, zero, zero, zero),
            (zero, zero, zero, zero),
            (neg_half, zero, zero, half),
        ),
        "psi+": (
            (zero, zero, zero, zero),
            (zero, half, half, zero),
            (zero, half, half, zero),
            (zero, zero, zero, zero),
        ),
        "psi-": (
            (zero, zero, zero, zero),
            (zero, half, neg_half, zero),
            (zero, neg_half, half, zero),
            (zero, zero, zero, zero),
        ),
    }

    for name, bell_rho in bell_states.items():
        res_w = construct_entanglement_witness(bell_rho, 2, 2)
        assert res_w.is_ok, f"{name} should succeed"
        cert = res_w.value
        assert cert.is_entangled is True, f"{name} must be detected as entangled"
        assert cert.entangled_value == Fraction(-1, 2), f"{name} value must be -1/2"

        v_res = verify_entanglement_witness(bell_rho, cert.witness_w, 2, 2)
        assert v_res.is_ok and v_res.value is True, f"{name} witness must pass verification"


def test_entanglement_witness_werner_state():
    """Verify construct_entanglement_witness detects Werner state for p = 1/2 > 1/3."""
    p = Fraction(1, 2)
    p_half = p / 2
    d_term = (1 - p) / 4
    zero = GaussianRational.from_parts(0, 0)

    rho_w = (
        (GaussianRational.from_parts(d_term, 0), zero, zero, zero),
        (zero, GaussianRational.from_parts(p_half + d_term, 0), GaussianRational.from_parts(-p_half, 0), zero),
        (zero, GaussianRational.from_parts(-p_half, 0), GaussianRational.from_parts(p_half + d_term, 0), zero),
        (zero, zero, zero, GaussianRational.from_parts(d_term, 0)),
    )
    res_w = construct_entanglement_witness(rho_w, 2, 2)
    assert res_w.is_ok
    cert = res_w.value
    assert cert.is_entangled is True
    assert cert.entangled_value == Fraction(-1, 8)
    assert verify_entanglement_witness(rho_w, cert.witness_w, 2, 2).is_ok


def test_capacity_pigeonhole_conflict():
    # 3 distinct Pythagorean phases in 2 bins -> conflict guaranteed
    u1 = GaussianRational.from_parts(1, 0)
    u2 = GaussianRational.from_parts(Fraction(3, 5), Fraction(4, 5))
    u3 = GaussianRational.from_parts(Fraction(3, 5), Fraction(-4, 5))

    res = phase_pigeonhole_conflict([u1, u2, u3], 2)
    assert res.is_ok
    assert res.value.conflict_indices is not None
