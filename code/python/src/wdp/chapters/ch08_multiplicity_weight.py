"""Canonical Chapter 8: Multiplicity, Additive Weight, and Finite Probability.

AuthorityEffect: None; constructive finite measures and pushforward valuations.
Governing claim: WDP-CH08-P01, P02, O01 (Normalized multiplicity and measure pushforward).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction


def normalize_finite_weights(masses: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    """Normalize a non-empty sequence of non-negative rational weights to sum to 1."""
    if not masses:
        raise ValueError("Mass sequence must be non-empty")
    frac_masses = tuple(require_fraction(m, "mass") for m in masses)
    if any(m < 0 for m in frac_masses):
        raise ValueError("Masses must be non-negative")
    total = sum(frac_masses, Fraction(0, 1))
    if total == 0:
        raise ValueError("Total mass must be strictly positive for normalization")
    return tuple(m / total for m in frac_masses)


def pushforward_measure(
    atom_masses: dict[str, Fraction],
    map_fn: dict[str, str],
) -> dict[str, Fraction]:
    """Compute the pushforward measure nu(B) = mu(f^-1(B))."""
    out: dict[str, Fraction] = {}
    for atom, mass in atom_masses.items():
        m_frac = require_fraction(mass, f"atom_mass[{atom}]")
        target = map_fn[atom]
        out[target] = out.get(target, Fraction(0, 1)) + m_frac
    return out


def evaluate_ch08() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 8 multiplicity and valuation invariants."""
    # Test normalization on masses (1, 2, 3, 4) => (1/10, 2/10, 3/10, 4/10)
    masses = (Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1))
    probs = normalize_finite_weights(masses)
    if sum(probs) != Fraction(1, 1):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Normalized probabilities sum to {sum(probs)} != 1",
        )

    # Test pushforward: {x1: 1/10, x2: 2/10, x3: 3/10, x4: 4/10} mapped by parity of index
    atom_dict = {"x1": probs[0], "x2": probs[1], "x3": probs[2], "x4": probs[3]}
    map_fn = {"x1": "odd", "x2": "even", "x3": "odd", "x4": "even"}
    nu = pushforward_measure(atom_dict, map_fn)
    # odd = 1/10 + 3/10 = 4/10 = 2/5, even = 2/10 + 4/10 = 6/10 = 3/5
    if nu["odd"] != Fraction(2, 5) or nu["even"] != Fraction(3, 5):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Pushforward measure mismatch: expected odd=2/5, even=3/5, got {nu}",
        )

    return Accepted({
        "chapter": 8,
        "probabilities_sum_to_one": True,
        "pushforward_measure_conserved": True,
        "nu_odd": nu["odd"],
        "nu_even": nu["even"],
        "authority_effect": AuthorityEffect.NONE,
    })
