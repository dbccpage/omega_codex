"""A7: fidelity-as-identity (spine L124).

Identity is contextual congruence p(x)=p(y); a witness (x, y, c) is a FAILED
transport of that identity through context c. Sameness in Q^1 is an inhabited
certificate, never definitional ==.
"""

from fractions import Fraction

from omega_abstract_algebra import (
    FiniteVectorSpace,
    MatrixMap,
    CochainComplex,
    QuotientWitness,
)
from omega_homotopy_type_theory import (
    FailedTransportWitness,
    detect_context_witness,
    fidelity_identity,
    IdentityType,
)
from omega_types.refusal import Refusal


def _multiply_collapse_cochain() -> CochainComplex:
    C0 = FiniteVectorSpace(["a"])
    C1 = FiniteVectorSpace(["e"])
    C2 = FiniteVectorSpace(["z"])
    d0 = MatrixMap(C0, C1, {("e", "a"): 10})
    d1 = MatrixMap(C1, C2, {})
    return CochainComplex(C0, C1, C2, d0, d1)


# --- failed-transport witness (x, y, c) -----------------------------------


def test_failed_transport_witness_detected():
    # p collapses x and y (p(x) == p(y) == 0, "same"), but under context c the
    # embedding rho(c) separates them, so identity FAILS to transport.
    def rho(c):
        return lambda v: v + c  # context shift by c

    # context c=1: p(2+1)=1, p(4+1)=1 -> still congruent (no failure)
    # context c=2: p(2+2)=0, p(4+2)=0 -> congruent
    # Choose a p/context that breaks: p = identity here exposes difference.
    def p(v):
        return v

    w = FailedTransportWitness(x=2, y=4, c=1, rho=rho, p=p)
    assert w.is_failed_transport() is True
    assert w.nu() == (2 + 1) - (4 + 1)  # = -2, nonzero defect


def test_transporting_identity_yields_no_witness():
    # p(rho(c) x) == p(rho(c) y): identity transports, so there is no witness.
    def p(v):
        return 0  # constant projection: everything congruent

    def rho(c):
        return lambda v: v + c

    result = detect_context_witness(2, 4, 1, rho, p)
    assert isinstance(result, Refusal)
    assert result.reason == "NoContextWitness"


def test_detect_returns_inhabited_witness_on_failure():
    def p(v):
        return v

    def rho(c):
        return lambda v: v * c

    result = detect_context_witness(2, 4, 3, rho, p)
    assert isinstance(result, FailedTransportWitness)
    assert result.is_failed_transport()


# --- fidelity-as-identity over Q^1 ----------------------------------------


def test_fidelity_identity_inhabited_certificate():
    cochain = _multiply_collapse_cochain()
    omega = cochain.C1.make_vector({"e": 1})
    omega_prime = cochain.C1.make_vector({})
    witness = QuotientWitness(cochain.C0.make_vector({"a": Fraction(1, 10)}))

    result = fidelity_identity(cochain, omega, omega_prime, witness)
    assert isinstance(result, IdentityType)
    assert result.A == "Q1"


def test_fidelity_identity_refuses_without_witness():
    cochain = _multiply_collapse_cochain()
    omega = cochain.C1.make_vector({"e": 1})
    omega_prime = cochain.C1.make_vector({})
    result = fidelity_identity(cochain, omega, omega_prime, None)
    assert isinstance(result, Refusal)
    assert result.reason == "FidelityNoWitness"


def test_fidelity_identity_refuses_float_shadow():
    cochain = _multiply_collapse_cochain()
    omega = cochain.C1.make_vector({"e": 1})
    omega_prime = cochain.C1.make_vector({})
    # float 0.1 witness: passes float ==, refused under exact arithmetic.
    witness = QuotientWitness(cochain.C0.make_vector({"a": 0.1}))
    result = fidelity_identity(cochain, omega, omega_prime, witness)
    assert isinstance(result, Refusal)
    assert result.reason == "FidelityCertificateUnverified"
