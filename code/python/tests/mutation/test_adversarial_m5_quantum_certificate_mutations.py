"""Mutation test: Adversarial tampering with quantum certificates, projectors, and witnesses.

AuthorityEffect: None; fail-closed certificate verification.
"""

from fractions import Fraction
import pytest

from wdp.core import GaussianRational, RefusalCode
from wdp.quantum_supplements import (
    HelstromCertificate,
    verify_helstrom_certificate,
    verify_entanglement_witness,
    spectral_projector_difference,
)


def test_tampered_helstrom_certificate_refused():
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))
    sigma = ((zero, zero), (zero, one))
    delta = ((one, zero), (zero, GaussianRational.from_parts(-1, 0)))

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
