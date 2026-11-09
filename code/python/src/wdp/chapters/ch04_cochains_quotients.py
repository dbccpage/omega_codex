"""Canonical Chapter 4: Finite Cochains, Quotients, and Certificates.

AuthorityEffect: None; constructive simplicial homology and exact rational dual certifiers.
Governing claim: WDP-CH04-P07, P08, P09 (Dual certificates and filled triangle signature).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from wdp.cochains import FiniteComplex, d0_matrix, d1_matrix
from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction, require_vector
from wdp.obstruction import compute_obstruction_signature


@dataclass(frozen=True)
class FilledTriangleResult:
    """Exact rational certificates for the filled triangle K3."""
    phi1: Fraction
    gamma2: Fraction
    d1_norm: Fraction
    r_cl: Fraction
    dual_circulation: tuple[Fraction, ...]
    potential: tuple[Fraction, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "phi1", require_fraction(self.phi1, "phi1"))
        object.__setattr__(self, "gamma2", require_fraction(self.gamma2, "gamma2"))
        object.__setattr__(self, "d1_norm", require_fraction(self.d1_norm, "d1_norm"))
        object.__setattr__(self, "r_cl", require_fraction(self.r_cl, "r_cl"))
        object.__setattr__(self, "dual_circulation", require_vector(self.dual_circulation, "dual_circulation"))
        object.__setattr__(self, "potential", require_vector(self.potential, "potential"))


def solve_triangle_circulation_certificate() -> FilledTriangleResult:
    """Solve the exact rational certificate on K3 with delta = (1, 1, 0).

    Constructs the oriented simplicial 2-complex K3, invokes the exact two-phase
    simplex LP solver over Q, and extracts the primal-dual optimality certificate.
    """
    k3 = FiniteComplex(
        vertices=(0, 1, 2),
        edges=((0, 1), (1, 2), (0, 2)),
        faces=((0, 1, 2),),
    )
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))

    sig_outcome = compute_obstruction_signature(k3, delta)
    if not sig_outcome.is_ok:
        raise RuntimeError(
            f"Failed to solve triangle circulation certificate: {sig_outcome.message}"
        )

    sig = sig_outcome.value
    cert = sig.certificate
    return FilledTriangleResult(
        phi1=cert.value,
        gamma2=sig.gamma2,
        d1_norm=sig.d1_opnorm,
        r_cl=sig.closure_ratio if sig.closure_ratio is not None else Fraction(0, 1),
        dual_circulation=cert.dual,
        potential=cert.potential,
    )


def compute_path_discrepancy(
    path1_edges: tuple[tuple[int, int], ...],
    path2_edges: tuple[tuple[int, int], ...],
    field: dict[tuple[int, int], Fraction],
) -> Fraction:
    """Compute the difference in path integrals along two paths with shared endpoints."""
    sum1 = sum((field.get(e, Fraction(0, 1)) for e in path1_edges), Fraction(0, 1))
    sum2 = sum((field.get(e, Fraction(0, 1)) for e in path2_edges), Fraction(0, 1))
    return sum1 - sum2


def verify_growth_monotonicity(
    before_phi1: Fraction,
    after_phi1: Fraction,
) -> bool:
    """Verify that cell attachment does not decrease quotient repair cost Phi1."""
    return after_phi1 >= before_phi1


def evaluate_ch04() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 4 cochain quotient certificates."""
    cert = solve_triangle_circulation_certificate()

    # Verify dual feasibility: d0^* y = 0
    # y = (y_01, y_12, y_02) = (1, 1, -1)
    # div(0) = -y_01 - y_02 = -1 - (-1) = 0
    # div(1) = y_01 - y_12 = 1 - 1 = 0
    # div(2) = y_12 + y_02 = 1 + (-1) = 0
    div0 = -cert.dual_circulation[0] - cert.dual_circulation[2]
    div1 = cert.dual_circulation[0] - cert.dual_circulation[1]
    div2 = cert.dual_circulation[1] + cert.dual_circulation[2]
    if div0 != 0 or div1 != 0 or div2 != 0:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Dual circulation does not satisfy divergence-free condition",
        )

    # Verify infinity norm bound: ||y||_infty <= 1
    if any(abs(y) > 1 for y in cert.dual_circulation):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Dual circulation violates infinity norm unit bound",
        )

    # Verify zero duality gap
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    dual_value = sum(y * d for y, d in zip(cert.dual_circulation, delta))
    if dual_value != cert.phi1:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Duality gap non-zero: dual {dual_value} != primal {cert.phi1}",
        )

    return Accepted({
        "chapter": 4,
        "phi1_quotient_norm": cert.phi1,
        "gamma2_closure_charge": cert.gamma2,
        "dual_divergence_free": True,
        "zero_duality_gap": True,
        "authority_effect": AuthorityEffect.NONE,
    })
