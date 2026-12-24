"""HoTT identity layer for Q^1: ``glue`` and fidelity-as-identity.

This connects the two currently-disconnected HoTT halves (audit: glue, A7):

* the ABSTRACT-ALGEBRA half -- the explicit Q^1 certificate
  ``Cert_{Q^1}(omega, omega') := Sigma (alpha : C^0) (omega - omega' = d0 alpha)``
  (``omega_abstract_algebra.quotient.CertQ1`` / ``equivalent``, EXACT arithmetic), and
* the HoTT half -- the identity type ``Path`` / ``IdentityType``
  (``omega_homotopy_type_theory.types``).

Spine doctrine (L120-125): *difference is primitive; sameness is certified
zero-difference.* Sameness in Q^1 is an **inhabited certificate**, never
definitional ``==``. ``glue`` lifts a verified certificate into an identity-type
``Path`` on Q^1; an unverified (or float-shadow) certificate REFUSES.

Fidelity-as-identity (L124): contextual congruence ``p(x)=p(y)`` is the identity;
a witness ``(x, y, c)`` is a **failed transport** of that identity through a
context ``c``. This module gives the minimal diagnostic model of that failure and
a ``fidelity_identity`` predicate over Q^1 (sameness = inhabited certificate).

FIREWALL: evidence/refusal only. Nothing here mints authority.
"""

from typing import Any, Callable, Optional

from omega_abstract_algebra.cochain import CochainComplex
from omega_abstract_algebra.finite_carrier import Vector
from omega_abstract_algebra.quotient import (
    CertQ1,
    QuotientWitness,
    equivalent,
    projection_to_Q1,
)
from omega_types.refusal import Refusal, Result

from .types import Path, IdentityType


# ---------------------------------------------------------------------------
# glue: Cert_{Q^1} -> Path on Q^1   (spine L123)
# ---------------------------------------------------------------------------


def glue(cochain: CochainComplex, cert: CertQ1) -> Result[Path]:
    """Lift a verified Q^1 certificate into an identity-type ``Path`` on Q^1.

    ``glue(cert) -> Path(q(omega), q(omega'))`` when the certificate verifies
    EXACTLY (witness ``alpha`` with ``omega - omega' = d0 alpha`` over rationals),
    else a typed ``Refusal``. The endpoints are the Q^1 representatives
    ``projection_to_Q1(cochain, omega)`` / ``projection_to_Q1(cochain, omega')``;
    the certificate is carried as the path's witness so the equivalence is
    *replayable*, never definitional ``==``.
    """
    if not isinstance(cert, CertQ1):
        return Refusal(
            "GlueInvalidCertificate",
            details=f"expected CertQ1, got {type(cert)}",
        )
    if not cert.verify(cochain):
        return Refusal(
            "GlueCertificateUnverified",
            details=(
                "omega - omega' != d0(alpha) under EXACT arithmetic; a "
                "float-shadow near-miss is not an inhabited certificate."
            ),
        )
    q_src = projection_to_Q1(cochain, cert.omega)
    q_tgt = projection_to_Q1(cochain, cert.omega_prime)
    return Path(q_src, q_tgt, certificate=("glue", cert.witness))


# ---------------------------------------------------------------------------
# Fidelity-as-identity (spine L124, S(16)-S(17))
# ---------------------------------------------------------------------------


class FailedTransportWitness:
    """A context witness ``(x, y, c)``: a FAILED transport of identity.

    Spine L124 / S(16)-S(17): identity is contextual congruence ``p(x)=p(y)``;
    a witness ``(x, y, c)`` certifies that congruence FAILS to transport through
    context ``c`` -- i.e. ``x`` and ``y`` agree under ``p`` (or are presumed
    same) but ``p(rho(c) x) != p(rho(c) y)``. The witness value is the defect
    ``nu(w) = p(rho(c) x) - p(rho(c) y)``; nonzero ``nu`` means failed transport.

    Diagnostic only: this exposes a congruence failure, it does not repair it.
    """

    def __init__(
        self,
        x: Any,
        y: Any,
        c: Any,
        rho: Callable[[Any], Callable[[Any], Any]],
        p: Callable[[Any], Any],
    ) -> None:
        self.x = x
        self.y = y
        self.c = c
        self.rho = rho
        self.p = p

    def nu(self) -> Any:
        """Context defect ``nu(w) = p(rho(c) x) - p(rho(c) y)``."""
        embed = self.rho(self.c)
        return self.p(embed(self.x)) - self.p(embed(self.y))

    def is_failed_transport(self) -> bool:
        """True iff identity fails to transport through ``c`` (``nu != 0``)."""
        return self.nu() != 0

    def __repr__(self) -> str:
        return f"FailedTransportWitness(x={self.x!r}, y={self.y!r}, c={self.c!r})"


def detect_context_witness(
    x: Any,
    y: Any,
    c: Any,
    rho: Callable[[Any], Callable[[Any], Any]],
    p: Callable[[Any], Any],
) -> Result["FailedTransportWitness"]:
    """Return the ``(x, y, c)`` witness iff it is a genuine failed transport.

    If ``p(rho(c) x) == p(rho(c) y)`` the identity transports (no witness) and a
    typed ``Refusal("NoContextWitness")`` is returned -- there is no defect to
    report. Otherwise the inhabited ``FailedTransportWitness`` is returned.
    """
    w = FailedTransportWitness(x, y, c, rho, p)
    if not w.is_failed_transport():
        return Refusal(
            "NoContextWitness",
            details="p(rho(c) x) == p(rho(c) y); identity transports through c.",
        )
    return w


def fidelity_identity(
    cochain: CochainComplex,
    omega: Vector,
    omega_prime: Vector,
    witness: Optional[QuotientWitness],
) -> Result[IdentityType]:
    """Fidelity-as-identity over Q^1: sameness = inhabited certificate.

    Two Q^1 points are *fidelity-identical* iff there is an inhabited certificate
    relating them (``omega - omega' = d0 alpha``, checked EXACTLY), NEVER by
    definitional ``==``. On success returns the ``IdentityType`` on Q^1
    (the proposition "these are the same in Q^1"), with the path produced by
    ``glue`` available as its inhabitant; on failure, a typed ``Refusal``.
    """
    if witness is None:
        return Refusal(
            "FidelityNoWitness",
            details="sameness in Q^1 requires an inhabited certificate, not ==.",
        )
    if not equivalent(cochain, omega, omega_prime, witness):
        return Refusal(
            "FidelityCertificateUnverified",
            details="omega - omega' != d0(alpha) under EXACT arithmetic.",
        )
    q_src = projection_to_Q1(cochain, omega)
    q_tgt = projection_to_Q1(cochain, omega_prime)
    return IdentityType(A="Q1", x=q_src, y=q_tgt)
