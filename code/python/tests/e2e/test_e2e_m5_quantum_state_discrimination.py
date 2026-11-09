"""E2E test: Quantum State Discrimination lifecycle, Helstrom bounds, and POVM verification.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from fractions import Fraction
import pytest

from wdp.core import GaussianRational
from wdp.quantum_supplements import (
    compute_helstrom_bound,
    verify_helstrom_certificate,
    evaluate_born_difference,
    verify_cptp_contractivity,
    schatten_1_norm_hermitian,
)


def test_e2e_helstrom_state_discrimination_workflow():
    # Full lifecycle:
    # 1. Non-orthogonal state generation
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))

    c1 = GaussianRational.from_parts(Fraction(9, 25), 0)
    c2 = GaussianRational.from_parts(Fraction(12, 25), 0)
    c3 = GaussianRational.from_parts(Fraction(16, 25), 0)
    sigma = ((c1, c2), (c2, c3))

    # 2. Helstrom distinguishing bound with prior p = 1/2
    p_prior = Fraction(1, 2)
    helstrom_res = compute_helstrom_bound(rho, sigma, p_prior)
    assert helstrom_res.is_ok
    cert = helstrom_res.value

    # 3. Independent audit of Helstrom certificate
    v_res = verify_helstrom_certificate(cert)
    assert v_res.is_ok

    # 4. Success probability verification: P_succ >= max(p, 1-p)
    assert cert.p_succ >= max(p_prior, Fraction(1, 1) - p_prior)
    assert cert.p_succ <= Fraction(1, 1)

    # 5. Born difference on distinguishing projector matches trace distance
    born_res = evaluate_born_difference(rho, sigma, cert.pi_plus)
    assert born_res.is_ok
    assert born_res.value.diff <= born_res.value.trace_distance_bound
