"""glue (spine L123): lift a verified Q^1 certificate into an identity Path.

glue(cert) -> Path(q(omega), q(omega')) when the certificate verifies EXACTLY,
else a typed Refusal. A float-shadow near-miss certificate REFUSES.
"""

from fractions import Fraction

from omega_abstract_algebra import (
    FiniteVectorSpace,
    MatrixMap,
    CochainComplex,
    CertQ1,
)
from omega_homotopy_type_theory import glue, Path
from omega_types.refusal import Refusal


def _multiply_collapse_cochain() -> CochainComplex:
    C0 = FiniteVectorSpace(["a"])
    C1 = FiniteVectorSpace(["e"])
    C2 = FiniteVectorSpace(["z"])
    d0 = MatrixMap(C0, C1, {("e", "a"): 10})
    d1 = MatrixMap(C1, C2, {})
    return CochainComplex(C0, C1, C2, d0, d1)


def test_glue_returns_path_on_valid_certificate():
    cochain = _multiply_collapse_cochain()
    omega = cochain.C1.make_vector({"e": 1})
    omega_prime = cochain.C1.make_vector({})
    cert = CertQ1(omega, omega_prime, cochain.C0.make_vector({"a": Fraction(1, 10)}))

    path = glue(cochain, cert)
    assert isinstance(path, Path)
    assert path.source == omega  # endpoints are the Q^1 representatives
    assert path.target == omega_prime
    assert path.certificate[0] == "glue"


def test_glue_refuses_float_shadow_certificate():
    cochain = _multiply_collapse_cochain()
    omega = cochain.C1.make_vector({"e": 1})
    omega_prime = cochain.C1.make_vector({})
    # float 0.1 -> exact product != 1 -> certificate does not verify.
    bad_cert = CertQ1(omega, omega_prime, cochain.C0.make_vector({"a": 0.1}))

    result = glue(cochain, bad_cert)
    assert isinstance(result, Refusal)
    assert result.reason == "GlueCertificateUnverified"


def test_glue_refuses_non_certificate():
    cochain = _multiply_collapse_cochain()
    result = glue(cochain, object())
    assert isinstance(result, Refusal)
    assert result.reason == "GlueInvalidCertificate"
