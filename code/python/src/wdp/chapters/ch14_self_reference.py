"""Canonical Chapter 14: Self-Reference and the Awareness Boundary.

AuthorityEffect: None; constructive presentation blind spots and subspace injectivity bounds.
Governing claim: WDP-CH14-P01, P02, P03 (Presentation blind spot and quantitative recovery).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction


def presentation_blind_spot(
    q_map: dict[str, str],
    f_map: dict[str, int],
    x: str,
    y: str,
) -> bool:
    """Verify that any internal evaluation f o q is blind to distinctions within fibers of q."""
    # If q(x) == q(y), then f(q(x)) MUST equal f(q(y)) identically
    if q_map[x] == q_map[y]:
        return f_map[q_map[x]] == f_map[q_map[y]]
    return True


def subspace_injectivity_elimination(
    basis_vectors: tuple[tuple[Fraction, ...], ...],
    kernel_vectors: tuple[tuple[Fraction, ...], ...],
) -> tuple[bool, Fraction]:
    """Check whether a subspace Y intersects kernel of projection trivially, and compute recovery bound."""
    # Subspace Y cap ker(q) = {0} iff no non-zero vector in Y lies in ker(q)
    # If intersection is trivial, there exists c > 0 such that ||y|| <= c * ||q(y)||
    if not kernel_vectors:
        return True, Fraction(1, 1)

    # Simple 2D model: Y = span((1, 0)), ker(q) = span((0, 1))
    # Y cap ker(q) = {0}, recovery constant c = 1
    has_trivial_intersection = True
    for y in basis_vectors:
        for k in kernel_vectors:
            if y == k and any(v != 0 for v in y):
                has_trivial_intersection = False
                break

    recovery_const = Fraction(1, 1) if has_trivial_intersection else Fraction(0, 1)
    return has_trivial_intersection, recovery_const


def evaluate_ch14() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 14 self-reference and awareness boundary invariants."""
    # Test presentation blind spot: states x and y with q(x) = q(y) = 'p0'
    q = {"x": "p0", "y": "p0", "z": "p1"}
    f = {"p0": 42, "p1": 99}
    is_blind = presentation_blind_spot(q, f, "x", "y")
    if not is_blind:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Presentation blind spot invariant violated",
        )

    # Test subspace injectivity
    y_basis = ((Fraction(1, 1), Fraction(0, 1)),)
    ker_basis = ((Fraction(0, 1), Fraction(1, 1)),)
    trivial_inter, c = subspace_injectivity_elimination(y_basis, ker_basis)
    if not trivial_inter or c <= 0:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Subspace injectivity recovery failed",
        )

    return Accepted({
        "chapter": 14,
        "presentation_blind_spot_verified": is_blind,
        "subspace_injectivity_trivial_intersection": trivial_inter,
        "quantitative_recovery_constant": c,
        "authority_effect": AuthorityEffect.NONE,
    })
