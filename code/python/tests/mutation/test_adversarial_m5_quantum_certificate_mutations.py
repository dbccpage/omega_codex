"""Mutation test: Adversarial tampering with quantum certificates, projectors, and witnesses.

AuthorityEffect: None; fail-closed certificate verification.
"""

from dataclasses import replace
from fractions import Fraction
import pytest

from wdp.core import GaussianRational, RefusalCode
from wdp.quantum_supplements import (
    HelstromCertificate,
    compute_helstrom_bound,
    construct_entanglement_witness,
    gmat_eye,
    gmat_scale,
    gmat_sub,
    gmat_zeros,
    verify_helstrom_certificate,
    verify_entanglement_witness,
    spectral_projector_difference,
)


def test_tampered_helstrom_certificate_refused():
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))
    delta = (
        (GaussianRational.from_parts(Fraction(1, 2), 0), zero),
        (zero, GaussianRational.from_parts(Fraction(-1, 2), 0)),
    )

    # Tamper: Pi_+ + Pi_- != I
    pi_p = ((one, zero), (zero, zero))
    pi_m = ((one, zero), (zero, zero))  # Wrong! Should be (zero, one)

    tampered_cert = HelstromCertificate(
        p=Fraction(1, 2),
        rho=rho,
        sigma=sigma,
        delta=delta,
        pi_plus=pi_p,
        pi_minus=pi_m,
        p_succ=Fraction(1, 1),
        trace_distance=Fraction(1, 1),
        gap_zero_witness=True,
    )

    res = verify_helstrom_certificate(tampered_cert)
    assert not res.is_ok
    assert res.code == RefusalCode.CERTIFICATE_MISMATCH


def test_helstrom_suboptimal_and_invalid_measurement_mutations_refused():
    """Recurrence test for Finding 4:
    Reject both:
    1. Suboptimal feasible measurement Pi_+ = 0, Pi_- = I, p_succ = 1/2 on orthogonal states.
    2. Invalid non-PSD measurement Pi_+ = diag(2, 0), Pi_- = diag(-1, 1), p_succ = 3/2.
    """
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    two = GaussianRational.from_parts(2, 0)
    neg_one = GaussianRational.from_parts(-1, 0)

    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))

    valid_out = compute_helstrom_bound(rho, sigma, Fraction(1, 2))
    assert valid_out.is_ok
    valid_cert = valid_out.value
    assert verify_helstrom_certificate(valid_cert).is_ok

    # Mutation 1: Feasible measurement (Pi_+ = 0, Pi_- = I), but suboptimal (p_succ = 1/2 < 1)
    suboptimal_cert = replace(
        valid_cert,
        pi_plus=gmat_zeros(2, 2),
        pi_minus=gmat_eye(2),
        p_succ=Fraction(1, 2),
    )
    res_suboptimal = verify_helstrom_certificate(suboptimal_cert)
    assert not res_suboptimal.is_ok
    assert res_suboptimal.code == RefusalCode.CERTIFICATE_MISMATCH

    # Mutation 2: Invalid non-PSD measurement Pi_+ = diag(2, 0), Pi_- = diag(-1, 1), p_succ = 3/2
    invalid_meas_cert = replace(
        valid_cert,
        pi_plus=((two, zero), (zero, zero)),
        pi_minus=((neg_one, zero), (zero, one)),
        p_succ=Fraction(3, 2),
    )
    res_invalid_meas = verify_helstrom_certificate(invalid_meas_cert)
    assert not res_invalid_meas.is_ok
    assert res_invalid_meas.code == RefusalCode.CERTIFICATE_MISMATCH


def test_tampered_entanglement_witness_refused():
    # Witness that is positive on entangled state
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = (
        (one, zero, zero, zero),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
    )
    # W = I (positive everywhere)
    w = (
        (one, zero, zero, zero),
        (zero, one, zero, zero),
        (zero, zero, one, zero),
        (zero, zero, zero, one),
    )

    res = verify_entanglement_witness(rho, w, 2, 2)
    assert not res.is_ok
    assert res.code == RefusalCode.CERTIFICATE_MISMATCH


def test_separable_plus_plus_state_false_witness_refused():
    """Recurrence test for Finding 3:
    For the separable product state rho = |++><++| = (1/4) J_4 and W = I_4 - 2*rho,
    every diagonal entry of W is 1/2 >= 0 and Tr(W rho) = -1 < 0,
    but W^{T_B} = I_4 - 2*rho has eigenvalue -1 < 0 and is not positive semidefinite.
    verify_entanglement_witness must reject (rho, W) while accepting all 4 Bell-state witnesses.
    """
    quarter = GaussianRational.from_parts(Fraction(1, 4), 0)
    rho_sep = tuple(tuple(quarter for _ in range(4)) for _ in range(4))
    w_false = gmat_sub(gmat_eye(4), gmat_scale(Fraction(2, 1), rho_sep))

    res_sep = verify_entanglement_witness(rho_sep, w_false, 2, 2)
    assert not res_sep.is_ok
    assert res_sep.code == RefusalCode.CERTIFICATE_MISMATCH

    # Valid Bell-state witnesses must continue to be accepted
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    neg_half = GaussianRational.from_parts(Fraction(-1, 2), 0)
    zero = GaussianRational.from_parts(0, 0)
    bell_phi_plus = (
        (half, zero, zero, half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (half, zero, zero, half),
    )
    bell_psi_minus = (
        (zero, zero, zero, zero),
        (zero, half, neg_half, zero),
        (zero, neg_half, half, zero),
        (zero, zero, zero, zero),
    )
    for bell_rho in (bell_phi_plus, bell_psi_minus):
        cert_out = construct_entanglement_witness(bell_rho, 2, 2)
        assert cert_out.is_ok
        assert cert_out.value.is_entangled is True
        v_out = verify_entanglement_witness(bell_rho, cert_out.value.witness_w, 2, 2)
        assert v_out.is_ok and v_out.value is True
