"""Adversarial mutations targeting QuotientCertificate verification and LP solver."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp import (
    DiagnosticClass,
    FiniteComplex,
    QuotientCertificate,
    RefusalCode,
    Refused,
    compute_obstruction_signature,
    exact_quotient_l1,
    verify_quotient_certificate,
)


@pytest.fixture
def sample_valid_certificate(triangle_complex):
    # Triangle complex with non-trivial circulation cochain
    cochain = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    weights = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    res = exact_quotient_l1(triangle_complex, cochain, weights)
    assert res.is_ok
    cert = res.value
    ver = verify_quotient_certificate(cert)
    assert ver.is_ok
    return cert


def test_adversarial_potential_mutation_fails(sample_valid_certificate):
    cert = sample_valid_certificate
    # Perturb the potential vector f
    mutated_potential = list(cert.potential)
    mutated_potential[0] += Fraction(1, 1000)

    bad_cert = QuotientCertificate(
        complex_=cert.complex_,
        cochain=cert.cochain,
        weights=cert.weights,
        potential=tuple(mutated_potential),
        residual=cert.residual,
        value=cert.value,
        dual=cert.dual,
    )

    ver = verify_quotient_certificate(bad_cert)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_adversarial_dual_circulation_mutation_fails(sample_valid_certificate):
    cert = sample_valid_certificate
    # Perturb dual variable to break d0^* y = 0
    mutated_dual = list(cert.dual)
    mutated_dual[0] += Fraction(1, 10)

    bad_cert = QuotientCertificate(
        complex_=cert.complex_,
        cochain=cert.cochain,
        weights=cert.weights,
        potential=cert.potential,
        residual=cert.residual,
        value=cert.value,
        dual=tuple(mutated_dual),
    )

    ver = verify_quotient_certificate(bad_cert)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_adversarial_dual_bound_violation_fails(sample_valid_certificate):
    cert = sample_valid_certificate
    # Perturb dual variable to exceed weight bound |y_e| <= w_e
    mutated_dual = list(cert.dual)
    mutated_dual[0] = cert.weights[0] + Fraction(1, 1)

    bad_cert = QuotientCertificate(
        complex_=cert.complex_,
        cochain=cert.cochain,
        weights=cert.weights,
        potential=cert.potential,
        residual=cert.residual,
        value=cert.value,
        dual=tuple(mutated_dual),
    )

    ver = verify_quotient_certificate(bad_cert)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_adversarial_value_mismatch_fails(sample_valid_certificate):
    cert = sample_valid_certificate
    # Alter the certificate value so primal cost != certificate value
    bad_cert = QuotientCertificate(
        complex_=cert.complex_,
        cochain=cert.cochain,
        weights=cert.weights,
        potential=cert.potential,
        residual=cert.residual,
        value=cert.value + Fraction(1, 100),
        dual=cert.dual,
    )

    ver = verify_quotient_certificate(bad_cert)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_float_injection_firewall_refusal(sample_valid_certificate, triangle_complex):
    # Attempting to compute obstruction with float cochain triggers TypeError via firewall
    float_cochain = (1.0, 1.0, 0.0)
    with pytest.raises(TypeError, match="Float rejected"):
        exact_quotient_l1(triangle_complex, float_cochain)

    # Attempting with float weights triggers firewall
    cochain = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    float_weights = (1.0, 1.0, 1.0)
    with pytest.raises(TypeError, match="Float rejected"):
        exact_quotient_l1(triangle_complex, cochain, float_weights)
