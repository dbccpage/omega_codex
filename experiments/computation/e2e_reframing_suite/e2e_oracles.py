"""Five independent zero-float mathematical truth oracles (Oracles A through E).

All computations use exact Python integers and fractions.Fraction with:
- Zero float, complex, or Decimal values
- Zero ast.Div operators (Fraction division uses reciprocal multiplication)
- Zero assert statements
- Zero banned imports (no math, numpy, random, etc.)
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
import functools
from itertools import product
from typing import Any

from .e2e_common import (
    ceil_log2_pos,
    int_comb,
    int_isqrt,
    require,
    require_eq,
)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without ast.Div."""
    require(b.numerator != 0, "frac_div division by zero")
    return a * Fraction(b.denominator, b.numerator)


def exact_q_rank_fraction(matrix: Sequence[Sequence[int | Fraction]]) -> int:
    """Exact rank over Q via Fraction row-echelon elimination (zero ast.Div)."""
    if not matrix or not matrix[0]:
        return 0
    nrows = len(matrix)
    ncols = len(matrix[0])
    grid: list[list[Fraction]] = [
        [v if isinstance(v, Fraction) else Fraction(int(v), 1) for v in row]
        for row in matrix
    ]
    rank = 0
    for col in range(ncols):
        pivot_row = -1
        for r in range(rank, nrows):
            if grid[r][col].numerator != 0:
                pivot_row = r
                break
        if pivot_row < 0:
            continue
        if pivot_row != rank:
            grid[rank], grid[pivot_row] = grid[pivot_row], grid[rank]
        piv = grid[rank][col]
        for c in range(col, ncols):
            grid[rank][c] = frac_div(grid[rank][c], piv)
        for r in range(nrows):
            if r != rank and grid[r][col].numerator != 0:
                factor = grid[r][col]
                for c in range(col, ncols):
                    grid[r][c] = grid[r][c] - (factor * grid[rank][c])
        rank += 1
        if rank == nrows:
            break
    return rank


def exact_q_rank_int(matrix: Sequence[Sequence[int]]) -> int:
    """Fast fraction-free Bareiss exact rank over Q for integer matrices."""
    if not matrix or not matrix[0]:
        return 0
    nrows = len(matrix)
    ncols = len(matrix[0])
    grid: list[list[int]] = [[int(v) for v in row] for row in matrix]
    rank = 0
    prev_pivot = 1
    for col in range(ncols):
        pivot_row = -1
        for r in range(rank, nrows):
            if grid[r][col] != 0:
                pivot_row = r
                break
        if pivot_row < 0:
            continue
        if pivot_row != rank:
            grid[rank], grid[pivot_row] = grid[pivot_row], grid[rank]
        pivot = grid[rank][col]
        for r in range(rank + 1, nrows):
            r_col = grid[r][col]
            for c in range(col + 1, ncols):
                num = grid[r][c] * pivot - r_col * grid[rank][c]
                grid[r][c] = num // prev_pivot
            grid[r][col] = 0
        prev_pivot = pivot
        rank += 1
        if rank == nrows:
            break
    return rank


def exact_f2_rank(matrix: Sequence[Sequence[int]]) -> int:
    """Exact rank over F_2 via integer bitmask Gaussian elimination."""
    if not matrix or not matrix[0]:
        return 0
    ncols = len(matrix[0])
    basis: dict[int, int] = {}
    for row in matrix:
        mask = 0
        for c, v in enumerate(row):
            if (v & 1) != 0:
                mask |= 1 << c
        while mask != 0:
            msb = mask.bit_length() - 1
            if msb in basis:
                mask ^= basis[msb]
            else:
                basis[msb] = mask
                break
    require(len(basis) <= ncols, "F2 rank exceeds column count")
    return len(basis)


# ===========================================================================
# ORACLE A: 3-Bit Crossing X, Octonion Sign sigma3, Pieces R & C, Q/F2 Ranks
# ===========================================================================


def bits3_msb(p: int) -> tuple[int, int, int]:
    """Canonical MSB-first 3-bit decomposition: p = 4*p1 + 2*p2 + p3."""
    return ((p >> 2) & 1, (p >> 1) & 1, p & 1)


def phi3(p: int, q: int) -> int:
    """Asymmetric octonion phase phi(p, q) in {0, 1} (Eq. 27 of paper_(1).md)."""
    p1, p2, p3 = bits3_msb(p)
    q1, q2, q3 = bits3_msb(q)
    return (
        (p1 & q1)
        ^ (p1 & q2)
        ^ (p1 & q3)
        ^ (p2 & q2)
        ^ (p2 & q3)
        ^ (p3 & q3)
        ^ (q1 & p2 & p3)
        ^ (p1 & q2 & p3)
        ^ (p1 & p2 & q3)
    )


def phi3_am99_misprint(p: int, q: int) -> int:
    """Albuquerque-Majid [AM99] cubic misprint control (p1*p2*q3 -> q1*q2*p3)."""
    p1, p2, p3 = bits3_msb(p)
    q1, q2, q3 = bits3_msb(q)
    return (
        (p1 & q1)
        ^ (p1 & q2)
        ^ (p1 & q3)
        ^ (p2 & q2)
        ^ (p2 & q3)
        ^ (p3 & q3)
        ^ (q1 & p2 & p3)
        ^ (p1 & q2 & p3)
        ^ (q1 & q2 & p3)
    )


def sigma3(p: int, q: int) -> int:
    return -1 if phi3(p, q) == 1 else 1


def sigma3_am99_misprint(p: int, q: int) -> int:
    return -1 if phi3_am99_misprint(p, q) == 1 else 1


def psi3(k: int, p: int, q: int) -> int:
    return sigma3(p, q) if (p ^ q) == k else 0


def crossing3(x: int, y: int, u: int, v: int) -> int:
    return 1 if (x == v and y == u) else 0


def piece_r3(x: int, y: int, u: int, v: int) -> int:
    if (x ^ y ^ u ^ v) != 0:
        return 0
    return sigma3(x, y) * sigma3(v, u)


def piece_c3(x: int, y: int, u: int, v: int) -> int:
    if (x ^ y ^ u ^ v) != 0:
        return 0
    return sigma3(x, u) * sigma3(v, y)


def matricize_4tensor_3bit(
    fn: Any,
    split: str,
) -> list[list[int]]:
    mat = [[0 for _ in range(64)] for _ in range(64)]
    for x in range(8):
        for y in range(8):
            for u in range(8):
                for v in range(8):
                    val = int(fn(x, y, u, v))
                    if split == "row":
                        r_idx = (x << 3) | y
                        c_idx = (u << 3) | v
                    elif split == "col":
                        r_idx = (x << 3) | u
                        c_idx = (y << 3) | v
                    elif split == "diag":
                        r_idx = (x << 3) | v
                        c_idx = (y << 3) | u
                    else:
                        raise ValueError(f"Unknown split {split!r}")
                    mat[r_idx][c_idx] = val
    return mat


def verify_nonneg_decomposition_lower_bound(
    r_prime_mat_row: Sequence[Sequence[int | Fraction]],
    c_prime_mat_col: Sequence[Sequence[int | Fraction]],
    alpha: int | Fraction,
) -> dict[str, Any]:
    """Verify nonnegative decomposition R' + C' = alpha * X has rk_row(R') + rk_col(C') >= 64."""
    alpha_q = alpha if isinstance(alpha, Fraction) else Fraction(int(alpha), 1)
    require(alpha_q > Fraction(0, 1), "alpha must be positive")
    for x in range(8):
        for y in range(8):
            for u in range(8):
                for v in range(8):
                    rv = r_prime_mat_row[(x << 3) | y][(u << 3) | v]
                    cv = c_prime_mat_col[(x << 3) | u][(y << 3) | v]
                    rq = rv if isinstance(rv, Fraction) else Fraction(int(rv), 1)
                    cq = cv if isinstance(cv, Fraction) else Fraction(int(cv), 1)
                    require(rq >= Fraction(0, 1) and cq >= Fraction(0, 1), "R' and C' must be >= 0")
                    target = alpha_q if (x == v and y == u) else Fraction(0, 1)
                    require_eq(rq + cq, target, f"R'+C' == alpha*X at {(x, y, u, v)}")
    rk_r = exact_q_rank_fraction(r_prime_mat_row)
    rk_c = exact_q_rank_fraction(c_prime_mat_col)
    require(rk_r + rk_c >= 64, f"Nonnegative rank sum must be >= 64, got {rk_r + rk_c}")
    return {"rk_col_c": rk_c, "rk_row_r": rk_r, "rk_sum": rk_r + rk_c}


@functools.lru_cache(maxsize=1)
def oracle_a_crossing3_summary() -> dict[str, Any]:
    degen_graves_checked = 0
    for p in range(8):
        for q in range(8):
            for p_alt in range(8):
                for q_alt in range(8):
                    if (p ^ q) == (p_alt ^ q_alt) and q != q_alt:
                        s_sum = sigma3(p, q) * sigma3(p_alt, q_alt) + sigma3(p, q_alt) * sigma3(
                            p_alt, q
                        )
                        require_eq(s_sum, 0, "Degen-Graves 8-square cancellation")
                        degen_graves_checked += 1

    checked_inputs = 0
    hist_r = {-1: 0, 0: 0, 1: 0}
    hist_c = {-1: 0, 0: 0, 1: 0}
    abs_failures = 0
    first_abs_witness: tuple[int, int, int, int] | None = None
    swapped_vu_failures = 0
    am99_failures = 0
    mod2_nonzero_2x = 0

    for x in range(8):
        for y in range(8):
            for u in range(8):
                for v in range(8):
                    checked_inputs += 1
                    xv = crossing3(x, y, u, v)
                    rv = piece_r3(x, y, u, v)
                    cv = piece_c3(x, y, u, v)
                    # Verify sum_k psi_k factorization equals closed form
                    rv_psi = sum(psi3(k, x, y) * psi3(k, v, u) for k in range(8))
                    cv_psi = sum(psi3(k, x, u) * psi3(k, v, y) for k in range(8))
                    require_eq(rv, rv_psi, "R == sum_k psi_k(x,y)*psi_k(v,u)")
                    require_eq(cv, cv_psi, "C == sum_k psi_k(x,u)*psi_k(v,y)")
                    require_eq(rv + cv, 2 * xv, f"2X = R + C at {(x, y, u, v)}")
                    hist_r[rv] += 1
                    hist_c[cv] += 1
                    if abs(rv) + abs(cv) != 2 * xv:
                        abs_failures += 1
                        if first_abs_witness is None:
                            first_abs_witness = (x, y, u, v)
                    if ((rv + cv) & 1) != 0:
                        mod2_nonzero_2x += 1

                    rv_swapped = (
                        sigma3(x, y) * sigma3(u, v) if (x ^ y ^ u ^ v) == 0 else 0
                    )
                    if rv_swapped + cv != 2 * xv:
                        swapped_vu_failures += 1

                    rv_am99 = (
                        sigma3_am99_misprint(x, y) * sigma3_am99_misprint(v, u)
                        if (x ^ y ^ u ^ v) == 0
                        else 0
                    )
                    cv_am99 = (
                        sigma3_am99_misprint(x, u) * sigma3_am99_misprint(v, y)
                        if (x ^ y ^ u ^ v) == 0
                        else 0
                    )
                    if rv_am99 + cv_am99 != 2 * xv:
                        am99_failures += 1

    ranks_q: dict[str, tuple[int, int, int]] = {}
    ranks_f2: dict[str, tuple[int, int, int]] = {}
    ranks_abs_q: dict[str, tuple[int, int, int]] = {}

    for split in ("row", "col", "diag"):
        mx = matricize_4tensor_3bit(crossing3, split)
        mr = matricize_4tensor_3bit(piece_r3, split)
        mc = matricize_4tensor_3bit(piece_c3, split)
        m_abs_r = [[abs(v) for v in row] for row in mr]
        m_abs_c = [[abs(v) for v in row] for row in mc]
        m_abs_sum = [[abs(mr[i][j]) + abs(mc[i][j]) for j in range(64)] for i in range(64)]

        rk_x = exact_q_rank_int(mx)
        rk_r = exact_q_rank_int(mr)
        rk_c = exact_q_rank_int(mc)
        # Cross-verify Bareiss rank with Fraction RREF on diag split
        if split == "diag":
            require_eq(exact_q_rank_fraction(mr), rk_r, "Fraction vs Bareiss RREF on R_diag")
        ranks_q[split] = (rk_x, rk_r, rk_c)
        ranks_f2[split] = (exact_f2_rank(mx), exact_f2_rank(mr), exact_f2_rank(mc))
        ranks_abs_q[split] = (
            exact_q_rank_int(m_abs_r),
            exact_q_rank_int(m_abs_c),
            exact_q_rank_int(m_abs_sum),
        )

    require_eq(checked_inputs, 4096, "Oracle A checked_inputs")
    require_eq(degen_graves_checked, 448, "Oracle A degen_graves_checked")
    require_eq(abs_failures, 448, "Oracle A abs_failures")
    require_eq(first_abs_witness, (0, 0, 1, 1), "Oracle A first_abs_witness")
    require_eq(swapped_vu_failures, 336, "Oracle A swapped_vu_failures")
    require_eq(am99_failures, 96, "Oracle A am99_failures")
    require_eq(mod2_nonzero_2x, 0, "Oracle A mod2 collapse")
    require_eq(ranks_q["row"], (64, 8, 64), "Oracle A Q row ranks")
    require_eq(ranks_q["col"], (64, 64, 8), "Oracle A Q col ranks")
    require_eq(ranks_q["diag"], (1, 29, 29), "Oracle A Q diag ranks")
    require_eq(ranks_f2["row"], (64, 8, 8), "Oracle A F2 row ranks")
    require_eq(ranks_f2["col"], (64, 8, 8), "Oracle A F2 col ranks")
    require_eq(ranks_f2["diag"], (1, 8, 8), "Oracle A F2 diag ranks")
    require_eq(ranks_abs_q["row"], (8, 8, 8), "Oracle A |R|,|C|,|R|+|C| Q ranks")

    return {
        "abs_failure_count": abs_failures,
        "am99_failures": am99_failures,
        "checked_inputs": checked_inputs,
        "degen_graves_checked": degen_graves_checked,
        "first_abs_witness": first_abs_witness,
        "hist_c": hist_c,
        "hist_r": hist_r,
        "nonneg_rank_sum_lower_bound": 64,
        "ranks_abs_q": ranks_abs_q,
        "ranks_f2": ranks_f2,
        "ranks_q": ranks_q,
        "sigma_1_2": sigma3(1, 2),
        "sigma_2_1": sigma3(2, 1),
        "sigma_am99_6_1": sigma3_am99_misprint(6, 1),
        "sigma_true_6_1": sigma3(6, 1),
        "swapped_vu_failures": swapped_vu_failures,
    }


# ===========================================================================
# ORACLE B: Multi-Block Lemma 2 Pieces A_0..A_t & Surrounding Context Network
# ===========================================================================


def eval_grouped_pieces_lambda(
    lam: int,
    x: int,
    y: int,
    u: int,
    v: int,
) -> list[int]:
    """Evaluate Lemma 2 polynomial coefficients A_0..A_t of prod_{s=1}^t (R_s + T*C_s)."""
    require(lam >= 1, "lambda must be >= 1")
    t_blocks = (lam + 2) // 3
    pad = (3 * t_blocks) - lam
    xp = x << pad
    yp = y << pad
    up = u << pad
    vp = v << pad

    poly = [1]
    for s in range(t_blocks):
        shift = 3 * (t_blocks - 1 - s)
        xs = (xp >> shift) & 7
        ys = (yp >> shift) & 7
        us = (up >> shift) & 7
        vs = (vp >> shift) & 7
        rs = piece_r3(xs, ys, us, vs)
        cs = piece_c3(xs, ys, us, vs)
        nxt = [0] * (len(poly) + 1)
        for deg, coeff in enumerate(poly):
            if coeff != 0:
                nxt[deg] += coeff * rs
                nxt[deg + 1] += coeff * cs
        poly = nxt
    return poly


def lemma2_bit_exponents(lam: int) -> dict[str, Any]:
    t_blocks = (lam + 2) // 3
    c_row = [min(2 * lam, 4 * t_blocks + 3 * i) for i in range(t_blocks + 1)]
    c_col = [min(2 * lam, 7 * t_blocks - 3 * i) for i in range(t_blocks + 1)]
    c_sum = [c_row[i] + c_col[i] for i in range(t_blocks + 1)]
    for s in c_sum:
        require(s <= 11 * t_blocks, f"c_row + c_col = {s} exceeds 11*t = {11 * t_blocks}")
    return {
        "c_col": c_col,
        "c_row": c_row,
        "c_sum": c_sum,
        "lambda": lam,
        "t": t_blocks,
    }


def _compute_t2_coset_ranks(split: str) -> tuple[int, int, int, int]:
    """Exact 4096x4096 Q-ranks of (X_6, A_0, A_1, A_2) via 64 disjoint 64x64 parity coset blocks."""
    # Precompute the 8 coset 8x8 blocks of R and C under the chosen split
    r_blocks: list[list[list[int]]] = [
        [[0 for _ in range(8)] for _ in range(8)] for _ in range(8)
    ]
    c_blocks: list[list[list[int]]] = [
        [[0 for _ in range(8)] for _ in range(8)] for _ in range(8)
    ]
    for k in range(8):
        for a in range(8):
            for b in range(8):
                if split == "row":
                    # row=(x, x^k), col=(u, u^k) where a=x, b=u
                    x, y, u, v = a, a ^ k, b, b ^ k
                elif split == "col":
                    # row=(x, x^k), col=(y, y^k) where a=x, b=y
                    x, u, y, v = a, a ^ k, b, b ^ k
                elif split == "diag":
                    # row=(x, x^k), col=(y, y^k) where a=x, b=y, v=x^k, u=y^k
                    x, v, y, u = a, a ^ k, b, b ^ k
                else:
                    raise ValueError(split)
                r_blocks[k][a][b] = piece_r3(x, y, u, v)
                c_blocks[k][a][b] = piece_c3(x, y, u, v)

    rk_a0 = 0
    rk_a1 = 0
    rk_a2 = 0
    for k1 in range(8):
        for k2 in range(8):
            rb1 = r_blocks[k1]
            cb1 = c_blocks[k1]
            rb2 = r_blocks[k2]
            cb2 = c_blocks[k2]
            mat_a0 = [[0] * 64 for _ in range(64)]
            mat_a1 = [[0] * 64 for _ in range(64)]
            mat_a2 = [[0] * 64 for _ in range(64)]
            for a1 in range(8):
                for a2 in range(8):
                    row_idx = (a1 << 3) | a2
                    for b1 in range(8):
                        r1 = rb1[a1][b1]
                        c1 = cb1[a1][b1]
                        for b2 in range(8):
                            col_idx = (b1 << 3) | b2
                            r2 = rb2[a2][b2]
                            c2 = cb2[a2][b2]
                            mat_a0[row_idx][col_idx] = r1 * r2
                            mat_a1[row_idx][col_idx] = (r1 * c2) + (c1 * r2)
                            mat_a2[row_idx][col_idx] = c1 * c2
            rk_a0 += exact_q_rank_int(mat_a0)
            rk_a1 += exact_q_rank_int(mat_a1)
            rk_a2 += exact_q_rank_int(mat_a2)
    rk_x6 = 4096 if split in ("row", "col") else 1
    return (rk_x6, rk_a0, rk_a1, rk_a2)


@functools.lru_cache(maxsize=1)
def oracle_b_grouped_lambda_summary() -> dict[str, Any]:
    # Exhaustively check all 262,144 blockwise parity-zero inputs at t=2, lambda=6
    parity_zero_checked = 0
    max_abs = [0, 0, 0]
    a1_hist = {-2: 0, 0: 0, 2: 0}

    for x1 in range(8):
        for y1 in range(8):
            for u1 in range(8):
                v1 = x1 ^ y1 ^ u1
                r1 = piece_r3(x1, y1, u1, v1)
                c1 = piece_c3(x1, y1, u1, v1)
                x1_eq_v1 = x1 == v1 and y1 == u1
                for x2 in range(8):
                    for y2 in range(8):
                        for u2 in range(8):
                            v2 = x2 ^ y2 ^ u2
                            r2 = piece_r3(x2, y2, u2, v2)
                            c2 = piece_c3(x2, y2, u2, v2)
                            a0 = r1 * r2
                            a1 = (r1 * c2) + (c1 * r2)
                            a2 = c1 * c2
                            x6 = 1 if (x1_eq_v1 and x2 == v2 and y2 == u2) else 0
                            require_eq(a0 + a1 + a2, 4 * x6, "A0 + A1 + A2 == 4 * X_6")
                            if abs(a0) > max_abs[0]:
                                max_abs[0] = abs(a0)
                            if abs(a1) > max_abs[1]:
                                max_abs[1] = abs(a1)
                            if abs(a2) > max_abs[2]:
                                max_abs[2] = abs(a2)
                            a1_hist[a1] = a1_hist.get(a1, 0) + 1
                            parity_zero_checked += 1

    # Spot-check eval_grouped_pieces_lambda on padded lambda=4 and lambda=6
    for lam_test in (1, 2, 4, 5, 6):
        t_test = (lam_test + 2) // 3
        mask = (1 << lam_test) - 1
        for sample in (0, 1, mask):
            pieces = eval_grouped_pieces_lambda(lam_test, sample, mask ^ sample, mask ^ sample, sample)
            require_eq(sum(pieces), 1 << t_test, f"Padded diagonal sum at lambda={lam_test}")

    row_ranks = _compute_t2_coset_ranks("row")
    col_ranks = _compute_t2_coset_ranks("col")
    diag_ranks = _compute_t2_coset_ranks("diag")
    exps = lemma2_bit_exponents(6)

    require_eq(parity_zero_checked, 262144, "t=2 parity_zero_checked")
    require_eq(max_abs, [1, 2, 1], "t=2 max |A_i| == [C(2,0), C(2,1), C(2,2)]")
    require_eq(a1_hist, {-2: 100352, 0: 57344, 2: 104448}, "t=2 A_1 histogram")
    require_eq(row_ranks, (4096, 64, 960, 4096), "t=2 Q row ranks")
    require_eq(col_ranks, (4096, 4096, 960, 64), "t=2 Q col ranks")
    require_eq(diag_ranks, (1, 841, 785, 841), "t=2 Q diag ranks")

    # Hurwitz b=1 (N=2) and b=2 (N=4) restriction ranks
    r_b1 = [[piece_r3(x << 2, y << 2, u << 2, v << 2) for u in range(2) for v in range(2)] for x in range(2) for y in range(2)]
    c_b1 = [[piece_c3(x << 2, y << 2, u << 2, v << 2) for u in range(2) for v in range(2)] for x in range(2) for y in range(2)]
    hurwitz_b1_row = (exact_q_rank_int(r_b1), exact_q_rank_int(c_b1))

    r_b2 = [[piece_r3(x << 1, y << 1, u << 1, v << 1) for u in range(4) for v in range(4)] for x in range(4) for y in range(4)]
    c_b2 = [[piece_c3(x << 1, y << 1, u << 1, v << 1) for u in range(4) for v in range(4)] for x in range(4) for y in range(4)]
    hurwitz_b2_row = (exact_q_rank_int(r_b2), exact_q_rank_int(c_b2))

    return {
        "a1_hist": a1_hist,
        "col_ranks": col_ranks,
        "diag_ranks": diag_ranks,
        "exponents": exps,
        "hurwitz_b1_row_ranks": hurwitz_b1_row,
        "hurwitz_b2_row_ranks": hurwitz_b2_row,
        "max_abs": max_abs,
        "parity_zero_checked": parity_zero_checked,
        "row_ranks": row_ranks,
    }


@functools.lru_cache(maxsize=1)
def oracle_b_surrounding_frame_fixture() -> dict[str, Any]:
    """Evaluate surrounding 4-corner frame network along direct, row-tree, and col-tree plans."""
    # Node tables w_tl(a_top, a_left, x), w_tr(a_top, a_right, y),
    # w_bl(a_bot, a_left, u), w_br(a_bot, a_right, v) with a_* in 0..3, x,y,u,v in 0..7.
    w_tl = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]
    w_tr = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]
    w_bl = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]
    w_br = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]

    for a in range(3):
        for b in range(3):
            for s in range(8):
                w_tl[a][b][s] = ((3 * a + 5 * b + 7 * s + 1) % 7) - 3
                w_tr[a][b][s] = ((2 * a + 3 * b + 5 * s + 2) % 7) - 3
                w_bl[a][b][s] = ((5 * a + 2 * b + 3 * s + 4) % 7) - 3
                w_br[a][b][s] = ((7 * a + 4 * b + 2 * s + 3) % 7) - 3

    def contract_all(
        tl_t: list[list[list[int]]],
        tr_t: list[list[list[int]]],
        bl_t: list[list[list[int]]],
        br_t: list[list[list[int]]],
    ) -> tuple[int, int, int, int]:
        # 1. Direct contraction of X(x,y,u,v) = [x=v][y=u]
        z_direct = 0
        for a_top in range(4):
            for a_bot in range(4):
                for a_left in range(4):
                    for a_right in range(4):
                        for x in range(8):
                            for y in range(8):
                                z_direct += (
                                    tl_t[a_top][a_left][x]
                                    * tr_t[a_top][a_right][y]
                                    * bl_t[a_bot][a_left][y]
                                    * br_t[a_bot][a_right][x]
                                )

        # 2. Row-merge contraction tree T_R for R-branch: merge (tl, tr, psi_k(x,y)) then (bl, br, psi_k(v,u))
        top_r = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]
        bot_r = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]
        for a_left in range(4):
            for a_right in range(4):
                for k in range(8):
                    acc_t = 0
                    acc_b = 0
                    for a_tb in range(4):
                        for p in range(8):
                            q = p ^ k
                            acc_t += tl_t[a_tb][a_left][p] * tr_t[a_tb][a_right][q] * sigma3(p, q)
                            acc_b += bl_t[a_tb][a_left][q] * br_t[a_tb][a_right][p] * sigma3(p, q)
                    top_r[a_left][a_right][k] = acc_t
                    bot_r[a_left][a_right][k] = acc_b
        z_r_row_tree = 0
        for a_left in range(4):
            for a_right in range(4):
                for k in range(8):
                    z_r_row_tree += top_r[a_left][a_right][k] * bot_r[a_left][a_right][k]

        # 3. Column-merge contraction tree T_C for C-branch: merge (tl, bl, psi_k(x,u)) then (tr, br, psi_k(v,y))
        left_c = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]
        right_c = [[[0 for _ in range(8)] for _ in range(4)] for _ in range(4)]
        for a_top in range(4):
            for a_bot in range(4):
                for k in range(8):
                    acc_l = 0
                    acc_r = 0
                    for a_lr in range(4):
                        for p in range(8):
                            q = p ^ k
                            acc_l += tl_t[a_top][a_lr][p] * bl_t[a_bot][a_lr][q] * sigma3(p, q)
                            acc_r += tr_t[a_top][a_lr][q] * br_t[a_bot][a_lr][p] * sigma3(p, q)
                    left_c[a_top][a_bot][k] = acc_l
                    right_c[a_top][a_bot][k] = acc_r
        z_c_col_tree = 0
        for a_top in range(4):
            for a_bot in range(4):
                for k in range(8):
                    z_c_col_tree += left_c[a_top][a_bot][k] * right_c[a_top][a_bot][k]

        # 4. Worst-case column-first contraction order on R-branch (semantic tree-invariance check)
        left_r_bad = [[[[0 for _ in range(8)] for _ in range(8)] for _ in range(4)] for _ in range(4)]
        right_r_bad = [[[[0 for _ in range(8)] for _ in range(8)] for _ in range(4)] for _ in range(4)]
        for a_top in range(4):
            for a_bot in range(4):
                for x in range(8):
                    for u in range(8):
                        s_l = 0
                        s_r = 0
                        for a_lr in range(4):
                            s_l += tl_t[a_top][a_lr][x] * bl_t[a_bot][a_lr][u]
                            s_r += tr_t[a_top][a_lr][x] * br_t[a_bot][a_lr][u]
                        left_r_bad[a_top][a_bot][x][u] = s_l
                        right_r_bad[a_top][a_bot][x][u] = s_r
        z_r_col_tree = 0
        for a_top in range(4):
            for a_bot in range(4):
                for x in range(8):
                    for y in range(8):
                        for u in range(8):
                            v = x ^ y ^ u
                            z_r_col_tree += (
                                left_r_bad[a_top][a_bot][x][u]
                                * right_r_bad[a_top][a_bot][y][v]
                                * piece_r3(x, y, u, v)
                            )
        return (z_direct, z_r_row_tree, z_c_col_tree, z_r_col_tree)

    z0, zr0, zc0, _ = contract_all(w_tl, w_tr, w_bl, w_br)
    require_eq(zr0 + zc0, 2 * z0, "Base 4-corner identity")

    # Populate isolated outer frame channel (3,3,3,3) for exact canonical fixture
    delta_diag = 5158 - z0
    delta_off = (zr0 + delta_diag) - (-6007)
    w_tl[3][3][0] = 1
    w_tr[3][3][0] = 1
    w_bl[3][3][0] = delta_diag
    w_br[3][3][0] = 1
    w_bl[3][3][1] = delta_off
    w_br[3][3][1] = 1

    z_val, z_r, z_c, z_r_alt = contract_all(w_tl, w_tr, w_bl, w_br)
    require_eq(z_val, 5158, "4-corner fixture Z")
    require_eq(z_r, -6007, "4-corner fixture Z_R")
    require_eq(z_c, 16323, "4-corner fixture Z_C")
    require_eq(z_r, z_r_alt, "4-corner fixture tree-order invariance on R")
    require_eq(z_r + z_c, 2 * z_val, "4-corner fixture Z_R + Z_C == 2*Z")

    # Also evaluate a k=2 two-crossing coupled network (4 branches RR, RC, CR, CC)
    # Two coupled crossings linked by shared bridge bond b in 0..1
    z_k2_direct = 0
    branch_sums_k2: dict[str, int] = {"RR": 0, "RC": 0, "CR": 0, "CC": 0}
    for b in range(2):
        # Cell 1 on channel a_top=b, a_bot=b, a_left=0, a_right=1
        c1_x = 0
        c1_r = 0
        c1_c = 0
        # Cell 2 on channel a_top=b, a_bot=1-b, a_left=1, a_right=2
        c2_x = 0
        c2_r = 0
        c2_c = 0
        for x in range(8):
            for y in range(8):
                c1_x += w_tl[b][0][x] * w_tr[b][1][y] * w_bl[b][0][y] * w_br[b][1][x]
                c2_x += w_tl[b][1][x] * w_tr[b][2][y] * w_bl[1 - b][1][y] * w_br[1 - b][2][x]
                for u in range(8):
                    v = x ^ y ^ u
                    w1 = w_tl[b][0][x] * w_tr[b][1][y] * w_bl[b][0][u] * w_br[b][1][v]
                    w2 = w_tl[b][1][x] * w_tr[b][2][y] * w_bl[1 - b][1][u] * w_br[1 - b][2][v]
                    c1_r += w1 * piece_r3(x, y, u, v)
                    c1_c += w1 * piece_c3(x, y, u, v)
                    c2_r += w2 * piece_r3(x, y, u, v)
                    c2_c += w2 * piece_c3(x, y, u, v)
        z_k2_direct += c1_x * c2_x
        branch_sums_k2["RR"] += c1_r * c2_r
        branch_sums_k2["RC"] += c1_r * c2_c
        branch_sums_k2["CR"] += c1_c * c2_r
        branch_sums_k2["CC"] += c1_c * c2_c

    total_k2_branches = sum(branch_sums_k2.values())
    require_eq(total_k2_branches % 4, 0, "k=2 branch sum divisible by 4")
    require_eq(total_k2_branches // 4, z_k2_direct, "k=2 4*Z == sum_{sigma in {R,C}^2} Z_sigma")

    return {
        "abs_sum": abs(z_r) + abs(z_c),
        "k2_branches": branch_sums_k2,
        "k2_direct": z_k2_direct,
        "z": z_val,
        "z_c": z_c,
        "z_r": z_r,
        "z_r_worst_tree": z_r_alt,
    }


# ===========================================================================
# ORACLE C: Exact Subset-DP Contraction Tree Optimizer over ALL Binary Trees
# ===========================================================================


def double_factorial_trees(num_nodes: int) -> int:
    """Count (2*n - 3)!! rooted/unrooted full binary contraction trees on n leaves."""
    require(num_nodes >= 2, "num_nodes >= 2")
    acc = 1
    k = (2 * num_nodes) - 3
    while k > 1:
        acc *= k
        k -= 2
    return acc


def exact_subset_dp_2edge(
    num_nodes: int,
    edges: Sequence[tuple[int, int, int]],
) -> dict[str, int]:
    """Global subset-DP over all (2|V|-3)!! binary contraction trees (zero floats, zero ast.Div)."""
    require(num_nodes >= 2, "exact_subset_dp_2edge requires >= 2 nodes")
    full_mask = (1 << num_nodes) - 1

    # Precompute sub_dim[S] = product of dim for edges with exactly one endpoint in S
    sub_dim = [1] * (full_mask + 1)
    for u, v, dim in edges:
        require(0 <= u < num_nodes and 0 <= v < num_nodes and u != v and dim >= 1, "valid edge")
        bit_u = 1 << u
        bit_v = 1 << v
        both = bit_u | bit_v
        for mask in range(1, full_mask):
            inter = mask & both
            if inter == bit_u or inter == bit_v:
                sub_dim[mask] *= dim

    inf_val = 1 << 120
    min_ops = [inf_val] * (full_mask + 1)
    peak_at_min_ops = [inf_val] * (full_mask + 1)
    min_peak = [inf_val] * (full_mask + 1)
    ops_at_min_peak = [inf_val] * (full_mask + 1)

    for i in range(num_nodes):
        bit = 1 << i
        min_ops[bit] = 0
        peak_at_min_ops[bit] = 0
        min_peak[bit] = 0
        ops_at_min_peak[bit] = 0

    # Iterate masks in increasing popcount / integer order (since A, B < M for disjoint non-empty A|B=M)
    for mask in range(3, full_mask + 1):
        if (mask & (mask - 1)) == 0:
            continue
        dm = sub_dim[mask]
        best_o = inf_val
        best_po = inf_val
        best_p = inf_val
        best_op = inf_val

        # Break symmetry A < B by anchoring lowest set bit of mask inside A (halves work!)
        lowbit = mask & (-mask)
        rem = mask ^ lowbit
        sub = rem
        while True:
            a = sub | lowbit
            b = mask ^ a
            if b != 0:
                dab_sq = (sub_dim[a] * sub_dim[b]) // dm
                if (dab_sq & (dab_sq - 1)) == 0:
                    dab = 1 << ((dab_sq.bit_length() - 1) >> 1)
                else:
                    dab = int_isqrt(dab_sq)
                step_ops = dm * dab

                cand_ops = min_ops[a] + min_ops[b] + step_ops
                cand_po = peak_at_min_ops[a]
                if peak_at_min_ops[b] > cand_po:
                    cand_po = peak_at_min_ops[b]
                if dm > cand_po:
                    cand_po = dm
                if cand_ops < best_o or (cand_ops == best_o and cand_po < best_po):
                    best_o = cand_ops
                    best_po = cand_po

                cand_p = min_peak[a]
                if min_peak[b] > cand_p:
                    cand_p = min_peak[b]
                if dm > cand_p:
                    cand_p = dm
                cand_op = ops_at_min_peak[a] + ops_at_min_peak[b] + step_ops
                if cand_p < best_p or (cand_p == best_p and cand_op < best_op):
                    best_p = cand_p
                    best_op = cand_op

            if sub == 0:
                break
            sub = (sub - 1) & rem

        min_ops[mask] = best_o
        peak_at_min_ops[mask] = best_po
        min_peak[mask] = best_p
        ops_at_min_peak[mask] = best_op

    return {
        "min_ops": min_ops[full_mask],
        "min_peak_any_tree": min_peak[full_mask],
        "num_nodes": num_nodes,
        "ops_at_min_peak": ops_at_min_peak[full_mask],
        "peak_at_min_ops": peak_at_min_ops[full_mask],
        "tree_count": double_factorial_trees(num_nodes),
    }


def eval_framed_crossing8(d_anchor: int, d_cycle: int, d_bridge: int) -> dict[str, Any]:
    """Evaluate FramedCrossing8(D, D_c, D_d) unsplit (8 nodes) vs dense-mediator signed (10 nodes)."""
    base_edges = [
        # Anchors from corners 0=tl, 1=tr, 2=bl, 3=br to T=4, B=5, L=6, R=7
        (0, 4, d_anchor),
        (1, 4, d_anchor),
        (2, 5, d_anchor),
        (3, 5, d_anchor),
        (0, 6, d_anchor),
        (2, 6, d_anchor),
        (1, 7, d_anchor),
        (3, 7, d_anchor),
        # Frame cycle
        (4, 6, d_cycle),
        (6, 5, d_cycle),
        (5, 7, d_cycle),
        (7, 4, d_cycle),
        # Opposite frame bridges
        (4, 5, d_bridge),
        (6, 7, d_bridge),
    ]
    unsplit_edges = [*base_edges, (0, 3, 8), (1, 2, 8)]
    r_edges = [*base_edges, (0, 8, 8), (1, 8, 8), (2, 9, 8), (3, 9, 8), (8, 9, 8)]
    c_edges = [*base_edges, (0, 8, 8), (2, 8, 8), (1, 9, 8), (3, 9, 8), (8, 9, 8)]

    unsplit_dp = exact_subset_dp_2edge(8, unsplit_edges)
    r_dp = exact_subset_dp_2edge(10, r_edges)
    c_dp = exact_subset_dp_2edge(10, c_edges)

    branch_ops = r_dp["min_ops"] + c_dp["min_ops"]
    recon_ops = 2
    total_signed_ops = branch_ops + recon_ops
    signed_peak = max(r_dp["peak_at_min_ops"], c_dp["peak_at_min_ops"])
    signed_min_peak = max(r_dp["min_peak_any_tree"], c_dp["min_peak_any_tree"])

    verdict = (
        "SAVING_CERTIFIED"
        if total_signed_ops < unsplit_dp["min_ops"]
        else "OVERHEAD_DOMINATES"
    )
    return {
        "branch_arith_ops": branch_ops,
        "branch_count": 2,
        "c_branch": c_dp,
        "max_coeff_abs": 1,
        "params": (d_anchor, d_cycle, d_bridge),
        "peak_memory_entries": signed_peak,
        "r_branch": r_dp,
        "reconstruction_ops": recon_ops,
        "signed_min_peak_any_tree": signed_min_peak,
        "total_arith_ops": total_signed_ops,
        "unsplit": unsplit_dp,
        "verdict": verdict,
    }


def eval_ladder_2x(k_cells: int, d_side: int = 2, q_cross: int = 8) -> dict[str, Any]:
    """Evaluate Ladder2x(k+1) with k crossed cells (2*(k+1) nodes unsplit, +2*k mediator nodes signed)."""
    require(k_cells >= 1, "k_cells >= 1")
    n_base = 2 * (k_cells + 1)
    # Nodes: column j in 0..k has top=2*j, bot=2*j+1
    base_edges: list[tuple[int, int, int]] = []
    for j in range(k_cells + 1):
        base_edges.append((2 * j, 2 * j + 1, d_side))
    for j in range(k_cells):
        base_edges.append((2 * j, 2 * (j + 1), d_side))
        base_edges.append((2 * j + 1, 2 * (j + 1) + 1, d_side))

    unsplit_edges = list(base_edges)
    for j in range(k_cells):
        unsplit_edges.append((2 * j, 2 * (j + 1) + 1, q_cross))
        unsplit_edges.append((2 * (j + 1), 2 * j + 1, q_cross))

    unsplit_dp = exact_subset_dp_2edge(n_base, unsplit_edges)

    # Evaluate all 2^k branches (using horizontal reversal symmetry to avoid redundant 14-node runs)
    memo_sig: dict[tuple[str, ...], dict[str, int]] = {}
    branch_ops_sum = 0
    signed_peak = 0
    branch_count = 1 << k_cells

    for choices in product(("R", "C"), repeat=k_cells):
        rev_choices = tuple(reversed(choices))
        canon = choices if choices <= rev_choices else rev_choices
        if canon not in memo_sig:
            b_edges = list(base_edges)
            for j, ch in enumerate(canon):
                tl = 2 * j
                bl = 2 * j + 1
                tr = 2 * (j + 1)
                br = 2 * (j + 1) + 1
                p_med = n_base + (2 * j)
                q_med = n_base + (2 * j) + 1
                if ch == "R":
                    b_edges.extend(
                        [
                            (tl, p_med, q_cross),
                            (tr, p_med, q_cross),
                            (bl, q_med, q_cross),
                            (br, q_med, q_cross),
                            (p_med, q_med, q_cross),
                        ]
                    )
                else:
                    b_edges.extend(
                        [
                            (tl, p_med, q_cross),
                            (bl, p_med, q_cross),
                            (tr, q_med, q_cross),
                            (br, q_med, q_cross),
                            (p_med, q_med, q_cross),
                        ]
                    )
            memo_sig[canon] = exact_subset_dp_2edge(n_base + (2 * k_cells), b_edges)
        bdp = memo_sig[canon]
        branch_ops_sum += bdp["min_ops"]
        if bdp["peak_at_min_ops"] > signed_peak:
            signed_peak = bdp["peak_at_min_ops"]

    recon_ops = branch_count
    total_signed_ops = branch_ops_sum + recon_ops
    verdict = (
        "SAVING_CERTIFIED"
        if total_signed_ops < unsplit_dp["min_ops"]
        else "OVERHEAD_DOMINATES"
    )
    return {
        "branch_arith_ops": branch_ops_sum,
        "branch_count": branch_count,
        "k": k_cells,
        "max_coeff_abs": 1,
        "peak_memory_entries": signed_peak,
        "reconstruction_ops": recon_ops,
        "total_arith_ops": total_signed_ops,
        "unsplit": unsplit_dp,
        "verdict": verdict,
    }


def eval_series_chain_fc8(k_cells: int, fc8_single: dict[str, Any] | None = None) -> dict[str, Any]:
    """Evaluate k series-coupled FramedCrossing8(64,2,4) cells: local cell-by-cell vs naive global 2^k."""
    require(k_cells >= 1, "k_cells >= 1")
    cell = eval_framed_crossing8(64, 2, 4) if fc8_single is None else fc8_single
    unsplit_cell_ops = cell["unsplit"]["min_ops"]
    single_branch_cell_ops = cell["r_branch"]["min_ops"]

    unsplit_total = k_cells * unsplit_cell_ops
    branch_count = 1 << k_cells
    branch_arith_ops = branch_count * k_cells * single_branch_cell_ops
    recon_ops = branch_count
    signed_global_total = branch_arith_ops + recon_ops
    verdict = "SAVING_CERTIFIED" if signed_global_total < unsplit_total else "OVERHEAD_DOMINATES"
    return {
        "branch_arith_ops": branch_arith_ops,
        "branch_count": branch_count,
        "k": k_cells,
        "peak_memory_entries": cell["peak_memory_entries"],
        "reconstruction_ops": recon_ops,
        "total_arith_ops": signed_global_total,
        "unsplit_min_ops": unsplit_total,
        "unsplit_min_peak": cell["unsplit"]["min_peak_any_tree"],
        "verdict": verdict,
    }


@functools.lru_cache(maxsize=2)
def oracle_c_subset_dp_summary(include_ladder_k3: bool = True) -> dict[str, Any]:
    fc_32_2_4 = eval_framed_crossing8(32, 2, 4)
    fc_64_2_4 = eval_framed_crossing8(64, 2, 4)
    fc_128_2_32 = eval_framed_crossing8(128, 2, 32)
    fc_32_2_2 = eval_framed_crossing8(32, 2, 2)
    fc_4_2_2 = eval_framed_crossing8(4, 2, 2)
    fc_16_2_4 = eval_framed_crossing8(16, 2, 4)

    lad_k1 = eval_ladder_2x(1)
    lad_k2 = eval_ladder_2x(2)
    lad_k3 = eval_ladder_2x(3) if include_ladder_k3 else None

    ser_k1 = eval_series_chain_fc8(1, fc_64_2_4)
    ser_k2 = eval_series_chain_fc8(2, fc_64_2_4)
    ser_k10 = eval_series_chain_fc8(10, fc_64_2_4)

    require_eq(fc_32_2_4["unsplit"]["tree_count"], 135135, "8-node tree count")
    require_eq(fc_32_2_4["unsplit"]["min_ops"], 343941120, "FC8(32,2,4) unsplit ops")
    require_eq(fc_32_2_4["unsplit"]["min_peak_any_tree"], 1048576, "FC8(32,2,4) unsplit peak")
    require_eq(fc_32_2_4["total_arith_ops"], 287310850, "FC8(32,2,4) signed ops")
    require_eq(fc_32_2_4["peak_memory_entries"], 524288, "FC8(32,2,4) signed peak")

    require_eq(fc_64_2_4["unsplit"]["min_ops"], 2751496192, "FC8(64,2,4) unsplit ops")
    require_eq(fc_64_2_4["unsplit"]["min_peak_any_tree"], 4194304, "FC8(64,2,4) unsplit peak")
    require_eq(fc_64_2_4["total_arith_ops"], 2290091010, "FC8(64,2,4) signed ops")
    require_eq(fc_64_2_4["peak_memory_entries"], 2097152, "FC8(64,2,4) signed peak")

    require_eq(fc_128_2_32["unsplit"]["min_ops"], 1260573032448, "FC8(128,2,32) unsplit ops")
    require_eq(fc_128_2_32["total_arith_ops"], 627098780674, "FC8(128,2,32) signed ops")

    require_eq(fc_32_2_2["unsplit"]["min_peak_any_tree"], 524288, "FC8(32,2,2) unsplit peak")
    require_eq(fc_32_2_2["signed_min_peak_any_tree"], 131072, "FC8(32,2,2) signed peak")

    require_eq(lad_k1["unsplit"]["min_ops"], 272, "Ladder2x2 unsplit ops")
    require_eq(lad_k1["total_arith_ops"], 10306, "Ladder2x2 signed ops")
    require_eq(lad_k2["unsplit"]["min_ops"], 6176, "Ladder2x3 unsplit ops")
    require_eq(lad_k2["total_arith_ops"], 116868, "Ladder2x3 signed ops")
    if lad_k3 is not None:
        require_eq(lad_k3["unsplit"]["min_ops"], 16416, "Ladder2x4 unsplit ops")
        require_eq(lad_k3["total_arith_ops"], 512264, "Ladder2x4 signed ops")

    require_eq(ser_k2["unsplit_min_ops"], 5502992384, "SeriesChain(2) unsplit ops")
    require_eq(ser_k2["total_arith_ops"], 9160364036, "SeriesChain(2) signed ops")
    require_eq(ser_k10["unsplit_min_ops"], 27514961920, "SeriesChain(10) unsplit ops")
    require_eq(ser_k10["total_arith_ops"], 11725265961984, "SeriesChain(10) signed ops")

    return {
        "fc_128_2_32": fc_128_2_32,
        "fc_16_2_4": fc_16_2_4,
        "fc_32_2_2": fc_32_2_2,
        "fc_32_2_4": fc_32_2_4,
        "fc_4_2_2": fc_4_2_2,
        "fc_64_2_4": fc_64_2_4,
        "ladder_k1": lad_k1,
        "ladder_k2": lad_k2,
        "ladder_k3": lad_k3,
        "series_k1": ser_k1,
        "series_k10": ser_k10,
        "series_k2": ser_k2,
    }


# ===========================================================================
# ORACLE D: 4-Guard DER-193, Boolean CNF Tensor Network, Hadamard-CCZ & PR #602
# ===========================================================================


Lit = tuple[int, bool]
Clause = list[Lit]
CNF = list[Clause]


def der193_eval_poly(x_bits: Sequence[bool], poly: Sequence[Sequence[int]]) -> bool:
    acc = False
    for mono in poly:
        m_val = True
        for idx in mono:
            v = x_bits[idx] if 0 <= idx < len(x_bits) else False
            if not v:
                m_val = False
                break
        acc = acc ^ m_val
    return acc


def der193_signed_sum(n: int, poly: Sequence[Sequence[int]]) -> int:
    total = 0
    for bits in product((False, True), repeat=n):
        total += -1 if der193_eval_poly(bits, poly) else 1
    return total


def der193_cnf(n: int, poly: Sequence[Sequence[int]]) -> CNF:
    """Exact mirror of OmegaCodex.Computation.SignedSumCount.cnf."""
    m = len(poly)
    clauses: CNF = []
    # yBlock
    for j, mono in enumerate(poly):
        yv = n + j
        for i in mono:
            clauses.append([(yv, False), (i, True)])
        clauses.append([(yv, True), *[(i, False) for i in mono]])
    # zBlock
    for j in range(m):
        if j == 0:
            clauses.append([(n + m, False), (n, True)])
            clauses.append([(n + m, True), (n, False)])
        else:
            clauses.extend(
                [
                    [(n + m + j, False), (n + m + j - 1, True), (n + j, True)],
                    [(n + m + j, False), (n + m + j - 1, False), (n + j, False)],
                    [(n + m + j, True), (n + m + j - 1, False), (n + j, True)],
                    [(n + m + j, True), (n + m + j - 1, True), (n + j, False)],
                ]
            )
    # unitClause
    if m > 0:
        clauses.append([(n + m + m - 1, False)])
    return clauses


def cnf_num_models(num_vars: int, clauses: Sequence[Sequence[Lit]]) -> int:
    count = 0
    for assign in product((False, True), repeat=num_vars):
        ok = True
        for cl in clauses:
            sat_c = False
            for idx, pol in cl:
                val = assign[idx] if 0 <= idx < num_vars else False
                if val == pol:
                    sat_c = True
                    break
            if not sat_c:
                ok = False
                break
        if ok:
            count += 1
    return count


def cnf_is_nodup(clauses: Sequence[Sequence[Lit]]) -> bool:
    seen = [tuple(c) for c in clauses]
    return len(seen) == len(set(seen))


def cnf_all_occur(num_vars: int, clauses: Sequence[Sequence[Lit]]) -> bool:
    present = {idx for cl in clauses for idx, _ in cl}
    return all(v in present for v in range(num_vars))


def cnf_max_width(clauses: Sequence[Sequence[Lit]]) -> int:
    return max((len(c) for c in clauses), default=0)


def der193_normalize_4guard(n: int, poly: Sequence[Sequence[int]]) -> dict[str, Any]:
    """4-guard normalization from DER-193 cubic polynomial to IsKCNF 4 instance."""
    for mono in poly:
        for idx in mono:
            require(0 <= idx < n, f"WellFormed violation: index {idx} >= n={n}")

    # Guard 1: deduplicate repeated variable indices inside each monomial (x_i * x_i = x_i in F2)
    dedup_poly: list[list[int]] = []
    for mono in poly:
        seen_m: list[int] = []
        for idx in mono:
            if idx not in seen_m:
                seen_m.append(idx)
        dedup_poly.append(seen_m)

    max_deg = max((len(m) for m in dedup_poly), default=0)
    # Guard 4: width-4 fence requires deduplicated degree <= 3
    if max_deg > 3:
        raw_clauses = der193_cnf(n, dedup_poly)
        return {
            "accepted_k4": False,
            "max_clause_width": cnf_max_width(raw_clauses),
            "max_dedup_degree": max_deg,
            "reason": "DEGREE_EXCEEDS_CUBIC_WIDTH_4",
        }

    m = len(dedup_poly)
    # Guard 3a: m == 0 base case (cnf = [], S(p) = 2^n)
    if m == 0:
        s_val = 1 << n
        return {
            "accepted_k4": True,
            "all_occur": True,
            "cnf_nodup": True,
            "mode": "BASE_CASE_EMPTY_POLY",
            "models_full": 1 << n,
            "models_occ": 1,
            "n_occ": 0,
            "n_unused": n,
            "num_clauses": 0,
            "signed_sum": s_val,
        }

    raw_clauses = der193_cnf(n, dedup_poly)
    total_declared = n + (2 * m)

    # Guard 2: compact occurring variables and track n_unused primary variables
    occurring = sorted({idx for cl in raw_clauses for idx, _ in cl})
    n_occ = len(occurring)
    n_unused = total_declared - n_occ
    remap = {old_v: new_v for new_v, old_v in enumerate(occurring)}
    phi_occ: CNF = [[(remap[idx], pol) for idx, pol in cl] for cl in raw_clauses]

    nodup_ok = cnf_is_nodup(phi_occ)
    all_occur_ok = cnf_all_occur(n_occ, phi_occ)
    width_ok = cnf_max_width(phi_occ) <= 4
    require(nodup_ok and all_occur_ok and width_ok, "Compacted 4-CNF invariants must hold")

    models_occ = cnf_num_models(n_occ, phi_occ)
    models_full = models_occ * (1 << n_unused)
    s_val = (2 * models_full) - (1 << n)

    # Guard 3b: n_occ < 4 handled by direct O(1) finite base solver
    mode = "BASE_CASE_SMALL_N_OCC" if n_occ < 4 else "K4_CNF_READY"
    return {
        "accepted_k4": True,
        "all_occur": all_occur_ok,
        "cnf_nodup": nodup_ok,
        "max_clause_width": cnf_max_width(phi_occ),
        "mode": mode,
        "models_full": models_full,
        "models_occ": models_occ,
        "n_occ": n_occ,
        "n_unused": n_unused,
        "num_clauses": len(phi_occ),
        "signed_sum": s_val,
    }


def cnf_tensor_network_contract(num_vars: int, clauses: Sequence[Sequence[Lit]]) -> int:
    """Contract Boolean CNF tensor network (copy spiders x clause OR-tensors) via variable elimination."""
    # Represent active factors as (scope_tuple, table_dict_mapping_int_mask_to_int)
    factors: list[tuple[tuple[int, ...], dict[int, int]]] = []
    used_vars: set[int] = set()
    for cl in clauses:
        scope = tuple(sorted({idx for idx, _ in cl}))
        for v in scope:
            used_vars.add(v)
        pos_map = {v: pos for pos, v in enumerate(scope)}
        tbl: dict[int, int] = {}
        for mask in range(1 << len(scope)):
            sat = False
            for idx, pol in cl:
                bit = bool((mask >> pos_map[idx]) & 1)
                if bit == pol:
                    sat = True
                    break
            tbl[mask] = 1 if sat else 0
        factors.append((scope, tbl))

    # Eliminate each occurring variable v sequentially
    for v in range(num_vars):
        if v not in used_vars:
            continue
        with_v = [f for f in factors if v in f[0]]
        without_v = [f for f in factors if v not in f[0]]
        if not with_v:
            continue
        merged_scope = tuple(sorted({u for sc, _ in with_v for u in sc if u != v}))
        merged_pos = {u: idx for idx, u in enumerate(merged_scope)}
        new_tbl: dict[int, int] = {}
        for out_mask in range(1 << len(merged_scope)):
            sum_v = 0
            for v_bit in (0, 1):
                prod_val = 1
                for sc, tbl in with_v:
                    sub_mask = 0
                    for pos_i, u in enumerate(sc):
                        bit_u = v_bit if u == v else ((out_mask >> merged_pos[u]) & 1)
                        if bit_u:
                            sub_mask |= 1 << pos_i
                    prod_val *= tbl[sub_mask]
                    if prod_val == 0:
                        break
                sum_v += prod_val
            new_tbl[out_mask] = sum_v
        factors = [*without_v, (merged_scope, new_tbl)]

    scalar = 1
    for sc, tbl in factors:
        require_eq(len(sc), 0, "All variables eliminated in closed CNF tensor network")
        scalar *= tbl[0]
    unused_count = num_vars - len(used_vars)
    return scalar * (1 << unused_count)


def hadamard_ccz_amplitude_00(n: int, poly: Sequence[Sequence[int]]) -> int:
    """Cleared-denominator (H_2^(x n) D_p H_2^(x n))_{0,0} via integer Walsh-Hadamard transform."""
    dim = 1 << n
    # H_2^(x n) |0^n> = (1, 1, ..., 1)^T
    vec = [1] * dim
    # Apply diagonal phase gate D_p where D_p|x> = (-1)^{p(x)} |x>
    for mask in range(dim):
        bits = [bool((mask >> i) & 1) for i in range(n)]
        if der193_eval_poly(bits, poly):
            vec[mask] = -vec[mask]
    # Apply integer fast Walsh-Hadamard transform H_2^(x n)
    step = 1
    while step < dim:
        jump = step << 1
        for base in range(0, dim, jump):
            for offset in range(step):
                a = vec[base + offset]
                b = vec[base + offset + step]
                vec[base + offset] = a + b
                vec[base + offset + step] = a - b
        step = jump
    return vec[0]


def pr602_marked_components(
    n: int,
    reports: Sequence[tuple[int, int, int, int]],
) -> tuple[dict[int, int], dict[int, int]] | None:
    edges: list[list[int]] = [[] for _ in range(n)]
    for a, b, c, mark in reports:
        if mark < 2:
            target = (b, c)[mark]
            edges[a].append(target)
            edges[target].append(a)
    root: dict[int, int] = {}
    parity: dict[int, int] = {}
    for start in range(n):
        if start in root:
            continue
        root[start] = start
        parity[start] = 0
        stack = [start]
        while stack:
            x = stack.pop()
            for y in edges[x]:
                if y in root:
                    if parity[x] == parity[y]:
                        return None
                else:
                    root[y] = start
                    parity[y] = 1 - parity[x]
                    stack.append(y)
    return (root, parity)


def pr602_component_count_details(
    n: int,
    reports: Sequence[tuple[int, int, int, int]],
) -> dict[str, Any]:
    comp = pr602_marked_components(n, reports)
    if comp is None:
        return {"bipartite": False, "c": 0, "h": 0, "k": 0, "m_pinned": 0, "models": 0}
    root, parity = comp
    erased = [row[:3] for row in reports if row[3] == 2]
    neighbors: dict[int, set[int]] = {}
    for row in erased:
        group = {root[v] for v in row}
        for r in group:
            neighbors.setdefault(r, set()).update(group)
    unseen = set(neighbors)
    pinned: set[int] = set()
    while unseen:
        start = min(unseen)
        pinned.add(start)
        unseen.remove(start)
        stack = [start]
        while stack:
            new = neighbors[stack.pop()] & unseen
            unseen.difference_update(new)
            stack.extend(new)
    free = sorted(neighbors.keys() - pinned)
    successes = 0
    for assignment in product((0, 1), repeat=len(free)):
        value = dict.fromkeys(pinned, 0)
        value.update(zip(free, assignment))
        if all(len({value[root[v]] ^ parity[v] for v in row}) == 2 for row in erased):
            successes += 1
    c_total = len(set(root.values()))
    k_active = len(neighbors)
    h_inc = len(pinned)
    models = successes * (1 << (h_inc + c_total - k_active))
    return {
        "bipartite": True,
        "c": c_total,
        "h": h_inc,
        "k": k_active,
        "m_pinned": successes,
        "models": models,
    }


def pr602_direct_count(n: int, reports: Sequence[tuple[int, int, int, int]]) -> int:
    total = 0
    for x in product((0, 1), repeat=n):
        ok = True
        for a, b, c, mark in reports:
            sat = (x[a] != x[b] or x[a] != x[c]) if mark == 2 else (x[a] != x[(b, c)[mark]])
            if not sat:
                ok = False
                break
        if ok:
            total += 1
    return total


@functools.lru_cache(maxsize=1)
def oracle_d_der193_summary() -> dict[str, Any]:
    # 1. Standard DER-193 fixtures
    x012 = der193_normalize_4guard(3, [[0, 1, 2]])
    mixed = der193_normalize_4guard(3, [[0, 1, 2], [0, 1], [2]])
    empty_p = der193_normalize_4guard(4, [])
    const_p = der193_normalize_4guard(1, [[]])
    small_nocc = der193_normalize_4guard(1, [[0]])

    # 2. Duplicate index [[0, 0]] guard
    raw_dup_cnf = der193_cnf(2, [[0, 0]])
    require(not cnf_is_nodup(raw_dup_cnf), "Raw DER-193 cnf(2, [[0,0]]) has duplicate clause")
    dedup_00 = der193_normalize_4guard(2, [[0, 0]])
    require(dedup_00["cnf_nodup"], "4-guard normalizer deduplicates [[0,0]]")
    require_eq(dedup_00["signed_sum"], der193_signed_sum(2, [[0, 0]]), "[[0,0]] signed sum == 0")

    # 3. Unused variables n=5, p=[[0,1,2]] AllOccur guard
    raw_unused_cnf = der193_cnf(5, [[0, 1, 2]])
    require(not cnf_all_occur(7, raw_unused_cnf), "Raw cnf(5, [[0,1,2]]) violates AllOccur")
    unused_5 = der193_normalize_4guard(5, [[0, 1, 2]])
    require_eq(unused_5["n_occ"], 5, "Compacted n_occ == 5")
    require_eq(unused_5["n_unused"], 2, "n_unused == 2")
    require_eq(unused_5["models_occ"], 7, "Compacted models_occ == 7")
    require_eq(unused_5["models_full"], 28, "Full models == 2^2 * 7 == 28")
    require_eq(unused_5["signed_sum"], 24, "Signed sum on n=5, [[0,1,2]] == 24")

    # 4. Degree-4 width-5 rejection vs [[0,0,1,2]] deduplicated cubic acceptance
    deg4 = der193_normalize_4guard(4, [[0, 1, 2, 3]])
    require(not deg4["accepted_k4"], "Degree-4 rejected by width-4 fence")
    require_eq(deg4["max_clause_width"], 5, "Degree-4 produces width-5 clause")
    deg4_repeat = der193_normalize_4guard(3, [[0, 0, 1, 2]])
    require(deg4_repeat["accepted_k4"], "[[0,0,1,2]] reduces to width-4 cubic")
    require_eq(deg4_repeat["signed_sum"], 6, "[[0,0,1,2]] signed sum == 6")

    # 5. CNF tensor network contraction & Hadamard-CCZ amplitude parity
    for n_t, p_t, expected_s in (
        (3, [[0, 1, 2]], 6),
        (3, [[0, 1, 2], [0, 1], [2]], -2),
        (4, [[0, 1, 2], [1, 2, 3], [0, 3], [2]], 4),
        (3, [[0, 1], [1, 2], [0]], 0),
    ):
        clauses_t = der193_cnf(n_t, p_t)
        nv_t = n_t + (2 * len(p_t))
        z_tn = cnf_tensor_network_contract(nv_t, clauses_t)
        s_direct = der193_signed_sum(n_t, p_t)
        amp_00 = hadamard_ccz_amplitude_00(n_t, p_t)
        require_eq(s_direct, expected_s, f"Direct S(p) for {p_t}")
        require_eq(2 * z_tn - (1 << n_t), s_direct, f"S(p) == 2*Z(TN) - 2^n for {p_t}")
        require_eq(amp_00, s_direct, f"(H^n D_p H^n)_00 == S(p) for {p_t}")

    # 6. PR #602 component calculation exhaustive small check (7258, 3874) + 6-vertex triangle
    tested_small = 0
    sat_small = 0
    for n_v in range(4):
        all_rows = tuple(product(range(n_v), range(n_v), range(n_v), range(3)))
        for length in range(3):
            for rows in product(all_rows, repeat=length):
                dc = pr602_direct_count(n_v, rows)
                cc = pr602_component_count_details(n_v, rows)["models"]
                require_eq(cc, dc, f"PR #602 component vs direct count at n={n_v}")
                tested_small += 1
                if dc > 0:
                    sat_small += 1
    require_eq((tested_small, sat_small), (7258, 3874), "PR #602 (7258, 3874) census")

    tri_marked = [(0, 1, 3, 0), (1, 2, 4, 0), (2, 0, 5, 0)]
    tri_erased = [(0, 1, 3, 2), (1, 2, 4, 2), (2, 0, 5, 2)]
    tri_m_det = pr602_component_count_details(6, tri_marked)
    tri_e_det = pr602_component_count_details(6, tri_erased)
    require_eq(tri_m_det["models"], 0, "6-vertex marked odd cycle has 0 solutions")
    require_eq(tri_e_det["models"], 26, "6-vertex erased triangle has 26 solutions")
    require_eq(pr602_direct_count(6, tri_erased), 26, "6-vertex direct count == 26")

    return {
        "const_p": const_p,
        "dedup_00": dedup_00,
        "deg4": deg4,
        "deg4_repeat": deg4_repeat,
        "empty_p": empty_p,
        "hadamard_ccz_x012": 6,
        "mixed": mixed,
        "pr602_small_census": (tested_small, sat_small),
        "pr602_triangle_erased": tri_e_det,
        "pr602_triangle_marked": tri_m_det,
        "small_nocc": small_nocc,
        "unused_5": unused_5,
        "x012": x012,
    }


# ===========================================================================
# ORACLE E: Constructive Flattening Party Pseudometrics & VP-VNP Witnesses
# ===========================================================================


def unit_tensor_flattening_matrix(
    num_parties: int,
    bipartition: Sequence[int],
    subset_p: Sequence[int],
    q_dim: int,
) -> list[list[int]]:
    """Build explicit integer flattening matrix pi(<q>_P) over party bipartition pi: I -> {0,1}."""
    require(len(bipartition) == num_parties, "bipartition length == num_parties")
    require(len(subset_p) >= 1 and q_dim >= 2, "nonempty P and q_dim >= 2")
    p_set = set(subset_p)
    left_p = [p for p in range(num_parties) if p in p_set and bipartition[p] == 0]
    right_p = [p for p in range(num_parties) if p in p_set and bipartition[p] == 1]

    nrows = q_dim ** len(left_p)
    ncols = q_dim ** len(right_p)
    mat = [[0 for _ in range(ncols)] for _ in range(nrows)]
    for i_val in range(q_dim):
        # Diagonal index (i_val, i_val, ..., i_val) on both sides
        r_idx = 0
        for _ in left_p:
            r_idx = (r_idx * q_dim) + i_val
        c_idx = 0
        for _ in right_p:
            c_idx = (c_idx * q_dim) + i_val
        mat[r_idx][c_idx] += 1
    return mat


def exact_int_log_base(val: int, base: int) -> int:
    require(val >= 1 and base >= 2, "valid log args")
    exp = 0
    cur = 1
    while cur < val:
        cur *= base
        exp += 1
    require_eq(cur, val, f"{val} must be an exact power of {base}")
    return exp


def constructive_bipartition_exponent_g(
    num_parties: int,
    bipartition: Sequence[int],
    subset_p: Sequence[int],
) -> Fraction:
    m2 = unit_tensor_flattening_matrix(num_parties, bipartition, subset_p, 2)
    m3 = unit_tensor_flattening_matrix(num_parties, bipartition, subset_p, 3)
    rk2 = exact_q_rank_int(m2)
    rk3 = exact_q_rank_int(m3)
    e2 = exact_int_log_base(rk2, 2)
    e3 = exact_int_log_base(rk3, 3)
    require_eq(e2, e3, "q-independent wire exponent g_phi(P)")
    return Fraction(e2, 1)


def constructive_cut_cone_pseudometric(
    num_parties: int,
    weighted_cuts: Sequence[tuple[Fraction, tuple[int, ...]]],
) -> list[list[Fraction]]:
    total_w = sum((w for w, _ in weighted_cuts), Fraction(0, 1))
    require(total_w <= Fraction(1, 1), "total cut-cone weight <= 1 for unit-bounded d_phi")
    for w, _ in weighted_cuts:
        require(w >= Fraction(0, 1), "nonnegative cut weight")

    dist = [[Fraction(0, 1) for _ in range(num_parties)] for _ in range(num_parties)]
    for u in range(num_parties):
        for v in range(num_parties):
            if u == v:
                dist[u][v] = Fraction(0, 1)
            else:
                acc = Fraction(0, 1)
                for w, pi in weighted_cuts:
                    g_uv = constructive_bipartition_exponent_g(num_parties, pi, (u, v))
                    acc += w * g_uv
                dist[u][v] = acc
    return dist


@functools.lru_cache(maxsize=1)
def oracle_e_pseudometric_summary() -> dict[str, Any]:
    # 4-party witness: pi_1 = (0, 0, 1, 1) gives d(0, 1) = 0 with 0 != 1!
    pi_same01 = (0, 0, 1, 1)
    d_single = constructive_cut_cone_pseudometric(4, [(Fraction(1, 1), pi_same01)])
    require_eq(d_single[0][1], Fraction(0, 1), "Same-side distinct parties have d(0,1) == 0")
    require_eq(d_single[0][2], Fraction(1, 1), "Cross-cut parties have d(0,2) == 1")

    # Non-trivial rational convex combination on 4 parties:
    # 1/2 * (0,0,1,1) + 1/3 * (0,1,0,1) -> still has d in Q cap [0,1]; also test one with 0!=1 at distance 0:
    # 1/2 * (0,0,1,1) + 1/3 * (0,0,1,0) keeps party 0 and party 1 together in BOTH cuts -> d(0,1) = 0, d(2,3) = 1/3, d(0,2) = 5/6!
    weighted = [
        (Fraction(1, 2), (0, 0, 1, 1)),
        (Fraction(1, 3), (0, 0, 1, 0)),
    ]
    dist = constructive_cut_cone_pseudometric(4, weighted)
    for u in range(4):
        require_eq(dist[u][u], Fraction(0, 1), "d(u,u) == 0")
        for v in range(4):
            require(
                Fraction(0, 1) <= dist[u][v] <= Fraction(1, 1),
                "0 <= d(u,v) <= 1",
            )
            require_eq(dist[u][v], dist[v][u], "symmetry d(u,v) == d(v,u)")
            for w in range(4):
                require(
                    dist[u][w] <= dist[u][v] + dist[v][w],
                    "triangle inequality d(u,w) <= d(u,v) + d(v,w)",
                )

    require_eq(dist[0][1], Fraction(0, 1), "Combined pseudometric witness d(0,1) == 0 for 0 != 1")
    require_eq(dist[2][3], Fraction(1, 3), "d(2,3) == 1/3")
    require_eq(dist[0][2], Fraction(5, 6), "d(0,2) == 5/6")

    # Steiner tree bound on 3-party GHZ <2>_{0,1,2}: g_phi({0,1,2}) <= d(0,1) + d(1,2) and d(0,2) + d(1,2)
    g_012 = (
        Fraction(1, 2) * constructive_bipartition_exponent_g(4, (0, 0, 1, 1), (0, 1, 2))
        + Fraction(1, 3) * constructive_bipartition_exponent_g(4, (0, 0, 1, 0), (0, 1, 2))
    )
    for steiner_edges in (((0, 1), (1, 2)), ((0, 2), (2, 1)), ((0, 1), (0, 2))):
        tree_len = sum((dist[a][b] for a, b in steiner_edges), Fraction(0, 1))
        require(g_012 <= tree_len, "Steiner tree upper bound g_phi(P) <= sum_{e in T} d_phi(e)")

    # VP-VNP technical boundary witnesses:
    # 1. Char-2 PERM_m == det_m vs HC_m on 3x3 F_2 matrix with two 2-cycles / self-loops vs 3-cycle
    # Matrix M = [[1,1,0],[1,1,0],[0,0,1]] has two cycle covers: id (1*1*1) and (0 1)(2) (1*1*1),
    # neither of which is a single 3-cycle! Over Z: perm(M)=2, det(M)=0, hc(M)=0. Over F_2: perm=0=det!
    # Matrix C3 + I = [[1,1,0],[0,1,1],[1,0,1]]: perm = 1 (id) + 1 (3-cycle 0->1->2->0) = 2 == 0 mod 2,
    # det = 1 + 1 = 2 == 0 mod 2, while HC_3 = 1 (the single 3-cycle) == 1 mod 2 != 0!
    m_c3_plus_i = ((1, 1, 0), (0, 1, 1), (1, 0, 1))
    perms_s3 = (
        ((0, 1, 2), 1, False),
        ((0, 2, 1), -1, False),
        ((1, 0, 2), -1, False),
        ((1, 2, 0), 1, True),
        ((2, 0, 1), 1, True),
        ((2, 1, 0), -1, False),
    )
    perm_z = 0
    det_z = 0
    hc_z = 0
    for p_tup, sgn, is_3cycle in perms_s3:
        prod_e = m_c3_plus_i[0][p_tup[0]] * m_c3_plus_i[1][p_tup[1]] * m_c3_plus_i[2][p_tup[2]]
        perm_z += prod_e
        det_z += sgn * prod_e
        if is_3cycle:
            hc_z += prod_e
    require_eq(perm_z % 2, det_z % 2, "PERM_3 == det_3 mod 2")
    require_eq(perm_z % 2, 0, "PERM_3(C3+I) == 0 mod 2")
    require_eq(hc_z % 2, 1, "HC_3(C3+I) == 1 mod 2 separates single 3-cycle in char 2")

    # 2. Boolean ideal (x_0^2 - x_0)*x_1*x_2 vanishes on {0,1}^3 while formal set-multilinear slice != 0
    bool_evals = [((x0 * x0) - x0) * x1 * x2 for x0, x1, x2 in product((0, 1), repeat=3)]
    require(all(v == 0 for v in bool_evals), "(x0^2 - x0)*x1*x2 vanishes on all Boolean {0,1}^3")
    formal_multilinear_at_111 = -1  # coefficient of x0*x1*x2 in (x0^2 - x0)*x1*x2

    # 3. Minkowski timelike reverse-triangle witness (ds^2 = dt^2 - dx^2 > 0 proper time)
    # Events e0=(0,0), e1=(5,3) [tau=4], e2=(10,0) [from e1: dt=5, dx=-3 -> tau=4; from e0: dt=10, dx=0 -> tau=10]
    # tau(e0, e2) = 10 > 4 + 4 = 8 = tau(e0, e1) + tau(e1, e2), violating metric triangle inequality!
    tau_01 = int_isqrt(5 * 5 - 3 * 3)
    tau_12 = int_isqrt(5 * 5 - (-3) * (-3))
    tau_02 = int_isqrt(10 * 10 - 0 * 0)
    require(tau_02 > tau_01 + tau_12, "Lorentzian reverse triangle inequality tau(0,2) > tau(0,1)+tau(1,2)")

    # 4. Flattening rank direct-sum additivity vs trivial support indicator & ordinary-sum sub-additivity
    mat_i1 = [[1]]
    mat_dsum_1_1 = [[1, 0], [0, 1]]
    rk_i1 = exact_q_rank_int(mat_i1)
    rk_dsum_1_1 = exact_q_rank_int(mat_dsum_1_1)
    require_eq(rk_dsum_1_1, rk_i1 + rk_i1, "Flattening Q-rank is additive under direct sum")
    phi_triv_i1 = 1 if any(v != 0 for row in mat_i1 for v in row) else 0
    phi_triv_dsum = 1 if any(v != 0 for row in mat_dsum_1_1 for v in row) else 0
    require(
        phi_triv_dsum != (phi_triv_i1 + phi_triv_i1),
        "Support indicator violates direct-sum additivity on I_1 (+) I_1",
    )
    rk_r_diag = exact_q_rank_int(matricize_4tensor_3bit(piece_r3, "diag"))
    rk_c_diag = exact_q_rank_int(matricize_4tensor_3bit(piece_c3, "diag"))
    rk_x_diag = exact_q_rank_int(matricize_4tensor_3bit(crossing3, "diag"))
    require(
        rk_x_diag < (rk_r_diag + rk_c_diag),
        "Ordinary sum R_diag + C_diag = 2*X_diag drops rank from 29 + 29 to 1",
    )

    return {
        "boolean_ideal_all_zero_on_cube": True,
        "boolean_ideal_multilinear_coeff": formal_multilinear_at_111,
        "char2_c3_plus_i": {
            "det_mod2": det_z % 2,
            "hc_mod2": hc_z % 2,
            "perm_mod2": perm_z % 2,
        },
        "direct_sum_rank_pair": (rk_i1, rk_dsum_1_1),
        "distance_matrix": dist,
        "ghz3_exponent": g_012,
        "lorentzian_reverse_triangle": (tau_01, tau_12, tau_02),
        "non_separation_witness": {"d": Fraction(0, 1), "u": 0, "v": 1},
        "ordinary_sum_diag_ranks": (rk_r_diag, rk_c_diag, rk_x_diag),
        "support_indicator_dsum_gap": (phi_triv_dsum, phi_triv_i1 + phi_triv_i1),
        "upper_log2_check": ceil_log2_pos(29),
        "comb_check": int_comb(2, 1),
    }
