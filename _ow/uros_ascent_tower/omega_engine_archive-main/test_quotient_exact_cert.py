"""U3: the Q^1 certificate relation must be EXACT (fractions.Fraction).

Spine L123-125: Cert_{Q^1}(omega, omega') := Sigma (alpha : C^0) (omega - omega' = d0 alpha).
The equality omega - omega' == d0(alpha) MUST be checked over exact rationals,
not the float shadow. The discriminator below is multiply-collapse: an integer
d0 coeff times a float alpha that float-`==` rounds back to the target, but whose
exact rational product is NOT the target.
"""

from fractions import Fraction

from omega_abstract_algebra import (
    FiniteVectorSpace,
    MatrixMap,
    CochainComplex,
    QuotientWitness,
    equivalent,
)


def _multiply_collapse_cochain() -> CochainComplex:
    # d0: C0=[a] -> C1=[e], coefficient 10 (integer).
    C0 = FiniteVectorSpace(["a"])
    C1 = FiniteVectorSpace(["e"])
    C2 = FiniteVectorSpace(["z"])
    d0 = MatrixMap(C0, C1, {("e", "a"): 10})
    d1 = MatrixMap(C1, C2, {})  # zero map; d1 d0 = 0 trivially
    return CochainComplex(C0, C1, C2, d0, d1)


def test_true_exact_witness_accepted():
    cochain = _multiply_collapse_cochain()
    # x - y = {e: 1}; alpha = {a: 1/10} EXACT -> d0 alpha = 10 * 1/10 = 1. Accept.
    x = cochain.C1.make_vector({"e": 1})
    y = cochain.C1.make_vector({})
    alpha = cochain.C0.make_vector({"a": Fraction(1, 10)})
    assert equivalent(cochain, x, y, QuotientWitness(alpha)) is True


def test_float_shadow_near_miss_refused():
    cochain = _multiply_collapse_cochain()
    x = cochain.C1.make_vector({"e": 1})
    y = cochain.C1.make_vector({})
    # alpha = 0.1 as a *float*. Under float ==, 10 * 0.1 == 1.0 -> would WRONGLY
    # pass. Exact: 10 * Fraction(0.1) != 1 -> must REFUSE.
    alpha_float = cochain.C0.make_vector({"a": 0.1})

    # Sanity: the near-miss really does pass under float arithmetic.
    assert 10 * 0.1 == 1.0

    assert equivalent(cochain, x, y, QuotientWitness(alpha_float)) is False


def test_genuine_nonwitness_refused():
    cochain = _multiply_collapse_cochain()
    x = cochain.C1.make_vector({"e": 1})
    y = cochain.C1.make_vector({})
    # alpha = 0 -> d0 alpha = 0 != {e:1}. Refuse (no witness).
    alpha = cochain.C0.make_vector({})
    assert equivalent(cochain, x, y, QuotientWitness(alpha)) is False


def test_exact_witness_with_fraction_storage_accepted():
    # Reflexive case omega - omega = 0 = d0(0).
    cochain = _multiply_collapse_cochain()
    x = cochain.C1.make_vector({"e": 3})
    alpha = cochain.C0.make_vector({})
    assert equivalent(cochain, x, x, QuotientWitness(alpha)) is True
