"""Integration test for Quantum Supplements pipeline (Wave 3).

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
    construct_entanglement_witness,
    verify_entanglement_witness,
)


def test_quantum_supplements_end_to_end_pipeline():
    # 1. State preparation: non-orthogonal states in M_2(Q(i))
    # rho = |0><0|, sigma = |+><+| where |+> = 3/5 |0> + 4/5 |1>
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))

    c1 = GaussianRational.from_parts(Fraction(9, 25), 0)
    c2 = GaussianRational.from_parts(Fraction(12, 25), 0)
    c3 = GaussianRational.from_parts(Fraction(16, 25), 0)
    sigma = ((c1, c2), (c2, c3))

    # 2. State discrimination
    helstrom_res = compute_helstrom_bound(rho, sigma, Fraction(1, 2))
    assert helstrom_res.is_ok
    cert = helstrom_res.value
    assert cert.p_succ >= Fraction(1, 2)
    assert verify_helstrom_certificate(cert).is_ok

    # 3. Born rule bound vs discrimination POVM
    born_res = evaluate_born_difference(rho, sigma, cert.pi_plus)
    assert born_res.is_ok
    assert born_res.value.satisfies_bound is True

    # 4. CPTP contractivity through identity Kraus channel
    eye = ((one, zero), (zero, one))
    contract_res = verify_cptp_contractivity(rho, sigma, [eye])
    assert contract_res.is_ok
    assert contract_res.value.contractive is True

    # 5. Composite Bell entanglement pipeline: test both |phi+> and |psi->
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    neg_half = GaussianRational.from_parts(Fraction(-1, 2), 0)
    bell_phi_plus = (
        (half, zero, zero, half),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (half, zero, zero, half),
    )
    w_res = construct_entanglement_witness(bell_phi_plus, 2, 2)
    assert w_res.is_ok
    assert w_res.value.is_entangled is True
    assert verify_entanglement_witness(bell_phi_plus, w_res.value.witness_w, 2, 2).is_ok

    bell_psi_minus = (
        (zero, zero, zero, zero),
        (zero, half, neg_half, zero),
        (zero, neg_half, half, zero),
        (zero, zero, zero, zero),
    )
    w_singlet = construct_entanglement_witness(bell_psi_minus, 2, 2)
    assert w_singlet.is_ok
    assert w_singlet.value.is_entangled is True
    assert verify_entanglement_witness(bell_psi_minus, w_singlet.value.witness_w, 2, 2).is_ok
