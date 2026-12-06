"""Deterministic finite controls and exact rational checks for Chapters 5-6 (FOC & Signed Bell).

Python standard library only (`fractions.Fraction`), zero mocks/stubs. Mirrors
`GenesisAtlas.Ch05` and `GenesisAtlas.Ch06`.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product


# ---------------------------------------------------------------------------
# Ch. 5: Cyclic Monodromy, Sender-View Chromaticity & Cochain Exactness
# ---------------------------------------------------------------------------


def twist_trans(i: int, j: int, b: bool) -> bool | None:
    if (i, j) in {(0, 1), (1, 0), (1, 2), (2, 1)}:
        return b
    if (i, j) in {(2, 0), (0, 2)}:
        return not b
    if i == j:
        return b
    return None


def flat_trans(i: int, j: int, b: bool) -> bool:
    return b


def check_monodromy_and_gluing() -> dict[str, object]:
    """Count consistent 3-patch assignments on twisted vs. flat bundles & 2-tag coloring."""
    # Global assignment (c0, c1, c2) respecting all non-None transitions
    twisted_globals = [
        (c0, c1, c2)
        for c0, c1, c2 in product((False, True), repeat=3)
        if twist_trans(0, 1, c0) == c1
        and twist_trans(1, 2, c1) == c2
        and twist_trans(2, 0, c2) == c0
    ]
    flat_globals = [
        (c0, c1, c2)
        for c0, c1, c2 in product((False, True), repeat=3)
        if flat_trans(0, 1, c0) == c1
        and flat_trans(1, 2, c1) == c2
        and flat_trans(2, 0, c2) == c0
    ]

    # SenderView chromaticity: 5 states (s0..s4) with K=2 fiber bound vs 3 views (u, v, w)
    states = [
        ("s0", False, "u", False),
        ("s1", False, "v", True),
        ("s2", False, "w", True),
        ("s3", True, "v", False),
        ("s4", True, "w", True),
    ]

    def valid_tag(tag_map: dict[str, object]) -> bool:
        for _, qx, hx, fx in states:
            for _, qy, hy, fy in states:
                if qx == qy and tag_map[hx] == tag_map[hy] and fx != fy:
                    return False
        return True

    valid_two_tag_maps = [
        {"u": cu, "v": cv, "w": cw}
        for cu, cv, cw in product((False, True), repeat=3)
        if valid_tag({"u": cu, "v": cv, "w": cw})
    ]
    three_tag_identity_valid = valid_tag({"u": 0, "v": 1, "w": 2})

    # Discrete H1(C3; Z/2) and integer (2, 2, 2) non-exactness
    z2_coboundaries = {
        (f0 ^ f1, f1 ^ f2, f2 ^ f0) for f0, f1, f2 in product((False, True), repeat=3)
    }
    even_parity_cochains = {
        (d0, d1, d2)
        for d0, d1, d2 in product((False, True), repeat=3)
        if (d0 ^ d1 ^ d2) is False
    }

    # Exact rational (2,2,2) integer cycle residual check (non-Lean CH11 Python oracle)
    w = (Fraction(2), Fraction(2), Fraction(2))
    # Open spanning-path gauge g = (0, -2, -4) zeros tree edges (0,1) and (1,2)
    g = (Fraction(0), Fraction(-2), Fraction(-4))
    path_tree_residual = abs(w[0] - (g[0] - g[1])) + abs(w[1] - (g[1] - g[2]))
    min_l1_over_bounded_int = min(
        abs(w[0] - (a - b)) + abs(w[1] - (b - c)) + abs(w[2] - (c - a))
        for a in range(-4, 5)
        for b in range(-4, 5)
        for c in range(-4, 5)
    )

    return {
        "twisted_global_sections": twisted_globals,
        "flat_global_sections": flat_globals,
        "valid_two_tag_count": len(valid_two_tag_maps),
        "three_tag_valid": three_tag_identity_valid,
        "z2_coboundaries_eq_even": z2_coboundaries == even_parity_cochains,
        "z2_coboundary_count": len(z2_coboundaries),
        "path_tree_residual": path_tree_residual,
        "min_l1_222_over_Z": min_l1_over_bounded_int,
    }


# ---------------------------------------------------------------------------
# Ch. 6: Signed Bell Negative-Mass Lower Bound & Five `14/5` CHSH Objects
# ---------------------------------------------------------------------------


def _sign(b: bool) -> int:
    return 1 if b else -1


def check_signed_bell_and_five_14_5() -> dict[str, object]:
    """Verify deterministic ±2 CHSH spectrum, codexSignedPR W=16/N=8, and 5 distinct 14/5 objects."""
    assigns = list(product((False, True), repeat=4))
    chsh_vals = []
    corr_rows = []
    for a0, a1, b0, b1 in assigns:
        e00 = _sign(a0) * _sign(b0)
        e01 = _sign(a0) * _sign(b1)
        e10 = _sign(a1) * _sign(b0)
        e11 = _sign(a1) * _sign(b1)
        val = e00 + e01 + e10 - e11
        chsh_vals.append(val)
        corr_rows.append((e00, e01, e10, e11, val))

    # Signed distribution v(s) = 1 + chshTerm(s)
    weights = [1 + val for val in chsh_vals]
    total_w = sum(weights)
    neg_mass = sum(-w for w in weights if w < 0)
    weighted_corrs = [
        sum(weights[i] * corr_rows[i][k] for i in range(16)) for k in range(4)
    ]

    # Four correlator tuples yielding exact 14/5 plus the two cleared integer inequalities
    four_tuples: dict[str, tuple[Fraction, Fraction, Fraction, Fraction]] = {
        "q2_receipt": (Fraction(3, 5), Fraction(3, 5), Fraction(4, 5), Fraction(-4, 5)),
        "isotropic": (Fraction(7, 10), Fraction(7, 10), Fraction(7, 10), Fraction(-7, 10)),
        "sec19_11": (Fraction(4, 5), Fraction(4, 5), Fraction(4, 5), Fraction(-2, 5)),
        "wigner": (Fraction(3, 5), Fraction(4, 5), Fraction(4, 5), Fraction(-3, 5)),
    }
    scores = {name: tup[0] + tup[1] + tup[2] - tup[3] for name, tup in four_tuples.items()}

    # 16 Q2 marginal cell probabilities for p_{ab}(x,y) = (1 + x*y*E_{ab})/4
    q2 = four_tuples["q2_receipt"]
    q2_cells = [
        Fraction(1 + x * y * corr, 4)
        for corr in q2
        for x in (-1, 1)
        for y in (-1, 1)
    ]

    return {
        "all_chsh_pm_two": all(v in (-2, 2) for v in chsh_vals),
        "signed_total_W": total_w,
        "signed_neg_mass_N": neg_mass,
        "two_N_ge_W": 2 * neg_mass >= total_w,
        "weighted_corrs": weighted_corrs,
        "four_tuples_distinct": len(set(four_tuples.values())) == 4,
        "all_four_scores_14_5": all(s == Fraction(14, 5) for s in scores.values()),
        "q2_cells_count": len(q2_cells),
        "q2_cells_all_positive": all(c > 0 for c in q2_cells),
        "ineq_14_gt_10": 14 > 2 * 5,
        "ineq_196_lt_200": 14 * 14 < 8 * 25,
    }

