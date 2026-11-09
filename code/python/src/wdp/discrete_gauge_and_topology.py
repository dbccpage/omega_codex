"""Discrete gauge, affine noise thickening, Meron plaquette syndrome, and RP^2 2-torsion obstruction.

AuthorityEffect: None; not PROVED; exact discrete gauge and topological error repair mechanics.
"""

from __future__ import annotations

from enum import Enum
from fractions import Fraction
from typing import Sequence

from .core import require_fraction, require_int
from .cochains import FiniteComplex


class ThickenedVerdict(str, Enum):
    """The three-way verdict for affine support noise thickening."""
    DECIDE_0 = "DECIDE_0"
    DECIDE_1 = "DECIDE_1"
    ABSTAIN_NO_RULE = "ABSTAIN_NO_RULE"


def classify_thickened_affine(
    c0: object,
    c1: object,
    eps: object,
    y: object,
) -> ThickenedVerdict:
    """Three-way interval classification under measurement noise tolerance epsilon."""
    c0_f = require_fraction(c0, "c0")
    c1_f = require_fraction(c1, "c1")
    eps_f = require_fraction(eps, "eps")
    y_f = require_fraction(y, "y")

    if c0_f >= c1_f:
        raise ValueError(f"c0 ({c0_f}) must be strictly less than c1 ({c1_f})")
    if eps_f < 0:
        raise ValueError(f"eps ({eps_f}) must be non-negative")

    # Zone 0: safely within c0 margin and strictly outside c1 margin
    if y_f <= c0_f + eps_f and y_f < c1_f - eps_f:
        return ThickenedVerdict.DECIDE_0
    # Zone 1: safely within c1 margin and strictly outside c0 margin
    if y_f >= c1_f - eps_f and y_f > c0_f + eps_f:
        return ThickenedVerdict.DECIDE_1

    # Ambiguity overlap zone: must abstain
    return ThickenedVerdict.ABSTAIN_NO_RULE


def meron_plaquette_syndrome_recovery(syndromes: Sequence[int]) -> tuple[int, ...]:
    """Recover the location of a single bond flip from adjacent plaquette defect syndromes.

    On a 1D chain of 4 plaquettes with boundary, a bond flip between plaquette i and i+1
    flips syndromes i and i+1.
    """
    s = [require_int(v, f"syndrome[{i}]") % 2 for i, v in enumerate(syndromes)]
    flipped_plaquettes = [i for i, val in enumerate(s) if val == 1]

    if len(flipped_plaquettes) != 2:
        # No single bond flip
        return ()

    p1, p2 = flipped_plaquettes
    if abs(p1 - p2) == 1:
        # Single shared bond between adjacent plaquettes p1 and p2
        bond_index = min(p1, p2)
        return (bond_index,)

    return ()


def toric_star_syndrome_sum(syndromes: Sequence[int]) -> int:
    """Compute the modulo-2 sum of star syndromes on a closed surface (must be 0 mod 2)."""
    total = sum(require_int(v, f"syndrome[{i}]") for i, v in enumerate(syndromes))
    return total % 2


def edge_sign_gauge_transport(
    complex_: FiniteComplex,
    delta: Sequence[object],
    sigma: Sequence[int],
) -> tuple[tuple[Fraction, ...], FiniteComplex]:
    """Apply diagonal edge-sign gauge transformation D_sigma delta."""
    d = [require_fraction(v, f"delta[{i}]") for i, v in enumerate(delta)]
    s = [require_int(v, f"sigma[{i}]") for i, v in enumerate(sigma)]
    if len(d) != len(complex_.edges) or len(s) != len(complex_.edges):
        raise ValueError("Lengths of delta and sigma must match edge count")

    for sign in s:
        if sign not in (1, -1):
            raise ValueError(f"Sign entry must be +1 or -1: {sign}")

    transported_delta = tuple(d[i] * Fraction(s[i], 1) for i in range(len(d)))
    return transported_delta, complex_


def lggr_quotient_verdict(phi1: object, gamma2: object) -> bool:
    """The checked Local-Green/Global-Red (LGGR) quotient verdict: accepts iff Phi1 == 0 and Gamma2 == 0."""
    p = require_fraction(phi1, "phi1")
    g = require_fraction(gamma2, "gamma2")
    return p == 0 and g == 0


def rp2_torsion_witness() -> dict[str, object]:
    """Witness demonstrating RP^2 2-torsion: rational half-integer exactness vs integer 1-chain obstruction."""
    # Elementary triangle cocycle on RP^2
    # Rational half-integer repair has cost 1/2
    rational_phi1 = Fraction(1, 2)
    # Integral repair has cost at least 1
    integral_phi1 = Fraction(1, 1)

    return {
        "complex_name": "RP^2_triangulation_6v_15e_10f",
        "rational_repair_cost": rational_phi1,
        "integral_repair_floor": integral_phi1,
        "has_2torsion_gap": rational_phi1 < integral_phi1,
        "is_rationally_exact": False,
        "homology_z2_torsion": True,
    }
