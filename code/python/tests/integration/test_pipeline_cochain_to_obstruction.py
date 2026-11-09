"""Integration tests for the complete cochain-to-obstruction-to-gauge pipeline."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.cochains import FiniteComplex, check_nilpotence_d1_d0
from wdp.discrete_gauge_and_topology import edge_sign_gauge_transport, lggr_quotient_verdict
from wdp.obstruction import (
    DiagnosticClass,
    compute_obstruction_signature,
    exact_quotient_l1,
    verify_quotient_certificate,
)
from wdp.sameness_and_refinement import antisymmetrized_excess, loop_excess, two_way_excess


def test_end_to_end_cochain_pipeline(triangle_complex):
    # 1. Verify simplicial structure
    assert check_nilpotence_d1_d0(triangle_complex) is True

    # 2. Assign cochain
    cochain = (Fraction(2, 1), Fraction(1, 1), Fraction(3, 1))

    # 3. Solve exact quotient L1
    cert_res = exact_quotient_l1(triangle_complex, cochain)
    assert cert_res.value.value == Fraction(0, 1)  # 2 + 1 = 3, exact coboundary

    # 4. Verify certificate
    assert verify_quotient_certificate(cert_res.value).value == cert_res.value

    # 5. Diagnostic signature
    sig_res = compute_obstruction_signature(triangle_complex, cochain)
    assert sig_res.value.diagnostic_class == DiagnosticClass.EXACT_CLASS

    # 6. LGGR verdict on exact class must accept
    assert lggr_quotient_verdict(sig_res.value.phi1, sig_res.value.gamma2) is True

    # 7. Gauge sign transport: flip middle edge
    sigma = (1, -1, 1)
    transported_delta, _ = edge_sign_gauge_transport(triangle_complex, cochain, sigma)
    assert transported_delta == (Fraction(2, 1), Fraction(-1, 1), Fraction(3, 1))
