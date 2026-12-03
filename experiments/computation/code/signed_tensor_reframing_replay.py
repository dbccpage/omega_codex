#!/usr/bin/env python3
"""Deterministic zero-float replay for signed tensor reframing and DER-193 bridges.

Replays in exact Python 3.12 standard-library integer and rational arithmetic:
1. 3-bit octonion crossing decomposition 2X = R + C on all 4,096 inputs, value counts,
   448 absolute-value sign-necessity failures, single-piece insufficiency, and F2 collapse.
2. Exact Q-ranks via Gauss-Jordan RREF over Fraction across row (64, 8, 64),
   col (64, 64, 8), and diag (1, 29, 29) splits, plus nonnegative rank-sum >= 64 bound.
3. Grouped Lemma 2 pieces A_0..A_t for t=1 (lambda=3) and t=2 (lambda=6, 4096x4096 RREF).
4. Surrounding finite tensor-network contractions for k=1 (4-corner) and k=2 (coupled 6-wire).
5. Exact subset-DP contraction tree cost accounting on FramedCrossing8 (net-saving family)
   and Ladder2x(k+1) plus SeriesCells (disappearing-saving families).
6. Constructive rational party pseudometrics, non-separation witness, and dual certificates.
7. 4-guard DER-193 CNF normalization, width-4-to-width-3 compiler, prefix-free bit codec,
   and cleared-denominator Hadamard-CCZ amplitude tie-out plus degree-2 dichotomy.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

CODE_DIR = Path(__file__).resolve().parent
if CODE_DIR.parent.name == "from_u0_to_computation":
    PACKAGE_DIR = CODE_DIR.parent
else:
    PACKAGE_DIR = CODE_DIR.parent.joinpath("from_u0_to_computation")
DEFAULT_RECEIPT_PATH = PACKAGE_DIR.parent.joinpath("docs", "evidence", "signed_tensor_reframing_receipt.json")


# ---------------------------------------------------------------------------
# Pure Integer, Rational, and JSON Exactness Helpers (Zero float, Zero Div)
# ---------------------------------------------------------------------------


def fast_gcd(a: int, b: int) -> int:
    x = abs(a)
    y = abs(b)
    if x == 0:
        return y
    if y == 0:
        return x
    both = x | y
    shift = (both & -both).bit_length() - 1
    x >>= (x & -x).bit_length() - 1
    while y:
        y >>= (y & -y).bit_length() - 1
        if x > y:
            x, y = y, x
        y -= x
    return x << shift


def int_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // fast_gcd(a, b)


def int_comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    kk = k if k <= n - k else n - k
    num = 1
    den = 1
    for idx in range(1, kk + 1):
        num *= n - kk + idx
        den *= idx
    return num // den


def exact_isqrt(val: int) -> int:
    if val < 0:
        raise ValueError("Negative input to exact_isqrt")
    if val <= 1:
        return val
    if (val & (val - 1)) == 0:
        half_exp = (val.bit_length() - 1) >> 1
        cand = 1 << half_exp
        if cand * cand != val:
            raise ValueError(f"Non-square power of two: {val}")
        return cand
    g = 1 << ((val.bit_length() + 1) >> 1)
    while True:
        ng = (g + (val // g)) >> 1
        if ng >= g:
            break
        g = ng
    if g * g != val:
        raise ValueError(f"Value {val} is not a square integer")
    return g


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if b.numerator == 0:
        raise ZeroDivisionError("Zero divisor in frac_div")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def rat_json(q: Fraction) -> dict[str, int]:
    return {"den": int(q.denominator), "num": int(q.numerator)}


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _to_exact_fraction(val: Any) -> Fraction:
    if isinstance(val, bool):
        raise TypeError("Boolean entry forbidden in exact rational contract")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    raise TypeError(f"Expected int or Fraction, got {type(val).__name__}")


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"Duplicate JSON key {key!r} forbidden in receipt JSON")
        out[key] = val
    return out


def parse_json_strict_no_floats(raw_bytes: bytes) -> Any:
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError("UTF-8 BOM present in JSON")

    def reject_float(tok: str) -> Any:
        raise ValueError(f"Float token {tok!r} forbidden in receipt JSON")

    return json.loads(
        raw_bytes.decode("utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
        object_pairs_hook=_reject_duplicate_json_keys,
    )


# ---------------------------------------------------------------------------
# Part 1: 3-Bit Octonion Crossing Kernel & F2 / Q Exact Linear Algebra
# ---------------------------------------------------------------------------


def bit3_str(idx: int) -> str:
    b1 = (idx >> 2) & 1
    b2 = (idx >> 1) & 1
    b3 = idx & 1
    return f"{b1}{b2}{b3}"


def phi3(p: int, q: int) -> int:
    p1 = (p >> 2) & 1
    p2 = (p >> 1) & 1
    p3 = p & 1
    q1 = (q >> 2) & 1
    q2 = (q >> 1) & 1
    q3 = q & 1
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


def sigma3(p: int, q: int) -> int:
    return -1 if phi3(p, q) == 1 else 1


def psi3(k: int, p: int, q: int) -> int:
    return sigma3(p, q) if (p ^ q) == k else 0


def crossing3(x: int, y: int, u: int, v: int) -> int:
    return 1 if (x == v and y == u) else 0


def piece_r(x: int, y: int, u: int, v: int) -> int:
    if (x ^ y ^ u ^ v) != 0:
        return 0
    return sigma3(x, y) * sigma3(v, u)


def piece_c(x: int, y: int, u: int, v: int) -> int:
    if (x ^ y ^ u ^ v) != 0:
        return 0
    return sigma3(x, u) * sigma3(v, y)


def exact_f2_rank(int_rows: list[list[int]]) -> int:
    if not int_rows:
        return 0
    ncols = len(int_rows[0])
    basis: dict[int, int] = {}
    for row in int_rows:
        mask = 0
        for col_idx, val in enumerate(row):
            if val & 1:
                mask |= 1 << (ncols - 1 - col_idx)
        cur = mask
        while cur:
            lead = cur.bit_length() - 1
            piv = basis.get(lead)
            if piv is None:
                basis[lead] = cur
                break
            cur ^= piv
    return len(basis)


def _normalize_primitive_int_row(row: list[int], start_col: int) -> list[int] | None:
    ncols = len(row)
    first_nz = -1
    g = 0
    for j in range(start_col, ncols):
        v = row[j]
        if v != 0:
            if first_nz < 0:
                first_nz = j
            av = abs(v)
            g = av if g == 0 else fast_gcd(g, av)
            if g == 1:
                break
    if first_nz < 0:
        return None
    if row[first_nz] < 0:
        if g > 1:
            for j in range(start_col, ncols):
                row[j] = (-row[j]) // g
        else:
            for j in range(start_col, ncols):
                row[j] = -row[j]
    elif g > 1:
        for j in range(start_col, ncols):
            row[j] //= g
    return row


def exact_q_rref(frac_rows: list[list[Fraction]]) -> tuple[int, list[list[Fraction]]]:
    """Compute exact rank and Reduced Row Echelon Form over Q (list[list[Fraction]])."""
    if not isinstance(frac_rows, (list, tuple)):
        raise TypeError("frac_rows must be a list or tuple of rows")
    m = len(frac_rows)
    if m == 0:
        return 0, []
    if not isinstance(frac_rows[0], (list, tuple)):
        raise TypeError("Each matrix row must be a list or tuple")
    n = len(frac_rows[0])

    work_rows: list[list[int]] = []
    seen_sigs: set[bytes | tuple[int, ...]] = set()
    for raw_row in frac_rows:
        if not isinstance(raw_row, (list, tuple)):
            raise TypeError("Each matrix row must be a list or tuple")
        if len(raw_row) != n:
            raise ValueError(f"Ragged matrix row length {len(raw_row)} != {n} in exact_q_rref")
        frow = [_to_exact_fraction(q_raw) for q_raw in raw_row]
        den_lcm = 1
        any_nz = False
        for q in frow:
            if q.numerator != 0:
                any_nz = True
                d = q.denominator
                if d != 1 and den_lcm % d != 0:
                    den_lcm = int_lcm(den_lcm, d)
        if not any_nz:
            continue
        if den_lcm == 1:
            irow = [int(q.numerator) for q in frow]
        else:
            irow = [int(q.numerator) * (den_lcm // int(q.denominator)) for q in frow]
        normed = _normalize_primitive_int_row(irow, 0)
        if normed is None:
            continue
        sig = tuple(normed)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            work_rows.append(normed)

    r_cnt = len(work_rows)
    pivot_cols: list[int] = []
    piv_row = 0
    for col in range(n):
        if piv_row >= r_cnt:
            break
        sel = -1
        for i in range(piv_row, r_cnt):
            if work_rows[i][col] != 0:
                sel = i
                break
        if sel < 0:
            continue
        if sel != piv_row:
            work_rows[piv_row], work_rows[sel] = work_rows[sel], work_rows[piv_row]
        prow = work_rows[piv_row]
        if prow[col] < 0:
            for j in range(col, n):
                prow[j] = -prow[j]
        pv = prow[col]
        nz_tail = [(j, prow[j]) for j in range(col + 1, n) if prow[j] != 0]
        for i in range(piv_row + 1, r_cnt):
            trow = work_rows[i]
            tv = trow[col]
            if tv == 0:
                continue
            g = fast_gcd(pv, tv)
            mul_t = pv // g
            mul_p = tv // g
            trow[col] = 0
            if mul_t == 1:
                for j, pv_j in nz_tail:
                    trow[j] -= mul_p * pv_j
            else:
                for j in range(col + 1, n):
                    if trow[j] != 0:
                        trow[j] *= mul_t
                for j, pv_j in nz_tail:
                    trow[j] -= mul_p * pv_j
            _normalize_primitive_int_row(trow, col + 1)
        pivot_cols.append(col)
        piv_row += 1

    rank = len(pivot_cols)
    for idx in range(rank - 1, -1, -1):
        pcol = pivot_cols[idx]
        prow = work_rows[idx]
        pv = prow[pcol]
        nz_tail = [(j, prow[j]) for j in range(pcol + 1, n) if prow[j] != 0]
        for above in range(idx):
            arow = work_rows[above]
            av = arow[pcol]
            if av == 0:
                continue
            g = fast_gcd(pv, av)
            mul_a = pv // g
            mul_p = av // g
            if mul_a != 1:
                for j in range(n):
                    if arow[j] != 0:
                        arow[j] *= mul_a
            arow[pcol] = 0
            for j, pv_j in nz_tail:
                arow[j] -= mul_p * pv_j
            _normalize_primitive_int_row(arow, 0)

    f_zero = Fraction(0, 1)
    f_one = Fraction(1, 1)
    rref_q: list[list[Fraction]] = []
    for idx in range(rank):
        pcol = pivot_cols[idx]
        prow = work_rows[idx]
        pv = prow[pcol]
        qrow = [f_zero if val == 0 else Fraction(val, pv) for val in prow]
        if qrow[pcol] != f_one:
            raise ValueError("Pivot entry in RREF failed unit check")
        rref_q.append(qrow)
    for _ in range(m - rank):
        rref_q.append([f_zero] * n)
    return rank, rref_q


def block_sparse_q_rank(sparse_rows: list[list[tuple[int, Fraction]]], ncols: int) -> int:
    """Decompose bipartite row-column support via Union-Find and sum exact_q_rref ranks."""
    if not _is_strict_int(ncols) or ncols < 0:
        raise ValueError(f"Invalid column count ncols={ncols!r} in block_sparse_q_rank")
    if not isinstance(sparse_rows, (list, tuple)):
        raise TypeError("sparse_rows must be a list or tuple")

    f_zero = Fraction(0, 1)
    parent = list(range(ncols))

    def find(a: int) -> int:
        root = a
        while parent[root] != root:
            root = parent[root]
        cur = a
        while cur != root:
            nxt = parent[cur]
            parent[cur] = root
            cur = nxt
        return root

    nonempty_rows: list[list[tuple[int, Fraction]]] = []
    active_cols: set[int] = set()
    for srow in sparse_rows:
        if not isinstance(srow, (list, tuple)):
            raise TypeError("Each sparse row must be a list or tuple of (col_idx, val) pairs")
        if not srow:
            continue
        row_acc: dict[int, Fraction] = {}
        for entry in srow:
            if not isinstance(entry, (list, tuple)) or len(entry) != 2:
                raise ValueError("Each sparse entry must be a 2-tuple (col_idx, val)")
            col_idx, raw_q = entry
            if not _is_strict_int(col_idx) or col_idx < 0 or col_idx >= ncols:
                raise ValueError(f"Column index {col_idx!r} out of range 0..{ncols - 1}")
            qval = _to_exact_fraction(raw_q)
            if col_idx in row_acc:
                row_acc[col_idx] = row_acc[col_idx] + qval
            else:
                row_acc[col_idx] = qval
        cleaned_row = [(c, q) for c, q in sorted(row_acc.items()) if q.numerator != 0]
        if not cleaned_row:
            continue
        nonempty_rows.append(cleaned_row)
        first_col = cleaned_row[0][0]
        active_cols.add(first_col)
        r0 = find(first_col)
        for col_idx, _ in cleaned_row[1:]:
            active_cols.add(col_idx)
            r1 = find(col_idx)
            if r0 != r1:
                parent[r1] = r0

    comp_cols: dict[int, list[int]] = {}
    for col_idx in sorted(active_cols):
        root = find(col_idx)
        comp_cols.setdefault(root, []).append(col_idx)

    comp_rows: dict[int, list[list[tuple[int, Fraction]]]] = {root: [] for root in comp_cols}
    for srow in nonempty_rows:
        root = find(srow[0][0])
        comp_rows[root].append(srow)

    total_rank = 0
    for root, cols in comp_cols.items():
        col_pos = {c: idx for idx, c in enumerate(cols)}
        sub_n = len(cols)
        sub_mat: list[list[Fraction]] = []
        for srow in comp_rows[root]:
            frow = [f_zero] * sub_n
            for col_idx, qval in srow:
                frow[col_pos[col_idx]] = qval
            sub_mat.append(frow)
        rk, rref_mat = exact_q_rref(sub_mat)
        if len(rref_mat) != len(sub_mat):
            raise ValueError("RREF row count mismatch")
        total_rank += rk
    return total_rank


def build_crossing_3bit_row_matrix() -> list[list[Fraction]]:
    """Build exact 64x64 row matricization (x, y) | (u, v) of crossing3 over Q."""
    f_zero = Fraction(0, 1)
    f_one = Fraction(1, 1)
    mat = [[f_zero] * 64 for _ in range(64)]
    for x in range(8):
        for y in range(8):
            r_xy = (x << 3) | y
            r_yx = (y << 3) | x
            mat[r_xy][r_yx] = f_one
    return mat


def replay_crossing_and_ranks() -> dict[str, Any]:
    checked = 0
    counts_x = {"0": 0, "1": 0}
    counts_r = {"-1": 0, "0": 0, "1": 0}
    counts_c = {"-1": 0, "0": 0, "1": 0}
    abs_failures = 0
    first_abs_witness: dict[str, Any] | None = None
    psi_all_ok = True
    mod2_all_zero = True

    f_cache = {v: Fraction(v, 1) for v in (-2, -1, 0, 1, 2)}
    f_zero = f_cache[0]

    row_x = [[f_zero] * 64 for _ in range(64)]
    row_r = [[f_zero] * 64 for _ in range(64)]
    row_c = [[f_zero] * 64 for _ in range(64)]
    col_x = [[f_zero] * 64 for _ in range(64)]
    col_r = [[f_zero] * 64 for _ in range(64)]
    col_c = [[f_zero] * 64 for _ in range(64)]
    diag_x = [[f_zero] * 64 for _ in range(64)]
    diag_r = [[f_zero] * 64 for _ in range(64)]
    diag_c = [[f_zero] * 64 for _ in range(64)]

    par_row = [[f_zero] * 64 for _ in range(64)]
    par_col = [[f_zero] * 64 for _ in range(64)]
    par_diag = [[f_zero] * 64 for _ in range(64)]

    int_row_x = [[0] * 64 for _ in range(64)]
    int_row_2x = [[0] * 64 for _ in range(64)]
    int_row_r = [[0] * 64 for _ in range(64)]
    int_row_c = [[0] * 64 for _ in range(64)]
    int_row_rc = [[0] * 64 for _ in range(64)]

    for x in range(8):
        for y in range(8):
            r_xy = (x << 3) | y
            for u in range(8):
                c_xu = (x << 3) | u
                d_yu = (y << 3) | u
                for v in range(8):
                    checked += 1
                    xv = crossing3(x, y, u, v)
                    rv = piece_r(x, y, u, v)
                    cv = piece_c(x, y, u, v)
                    if 2 * xv != rv + cv:
                        raise ValueError(f"2X != R + C at {(x, y, u, v)}")

                    psi_r = sum(psi3(k, x, y) * psi3(k, v, u) for k in range(8))
                    psi_c = sum(psi3(k, x, u) * psi3(k, v, y) for k in range(8))
                    if psi_r != rv or psi_c != cv:
                        psi_all_ok = False
                        raise ValueError(f"psi3 factorization mismatch at {(x, y, u, v)}")

                    counts_x[str(xv)] += 1
                    counts_r[str(rv)] += 1
                    counts_c[str(cv)] += 1

                    if abs(rv) + abs(cv) != 2 * xv:
                        abs_failures += 1
                        if first_abs_witness is None:
                            first_abs_witness = {
                                "C": cv,
                                "R": rv,
                                "X": xv,
                                "abs_sum": abs(rv) + abs(cv),
                                "bits": [bit3_str(x), bit3_str(y), bit3_str(u), bit3_str(v)],
                                "indices": [x, y, u, v],
                                "two_X": 2 * xv,
                            }

                    if ((rv + cv) & 1) != 0 or ((2 * xv) & 1) != 0:
                        mod2_all_zero = False

                    r_uv = (u << 3) | v
                    c_yv = (y << 3) | v
                    d_xv = (x << 3) | v
                    qx = f_cache[xv]
                    qr = f_cache[rv]
                    qc = f_cache[cv]
                    qp = f_cache[1 if (x ^ y ^ u ^ v) == 0 else 0]

                    row_x[r_xy][r_uv] = qx
                    row_r[r_xy][r_uv] = qr
                    row_c[r_xy][r_uv] = qc
                    col_x[c_xu][c_yv] = qx
                    col_r[c_xu][c_yv] = qr
                    col_c[c_xu][c_yv] = qc
                    diag_x[d_xv][d_yu] = qx
                    diag_r[d_xv][d_yu] = qr
                    diag_c[d_xv][d_yu] = qc

                    par_row[r_xy][r_uv] = qp
                    par_col[c_xu][c_yv] = qp
                    par_diag[d_xv][d_yu] = qp

                    int_row_x[r_xy][r_uv] = xv
                    int_row_2x[r_xy][r_uv] = 2 * xv
                    int_row_r[r_xy][r_uv] = rv
                    int_row_c[r_xy][r_uv] = cv
                    int_row_rc[r_xy][r_uv] = rv + cv

    if checked != 4096 or abs_failures != 448 or first_abs_witness is None:
        raise ValueError("Unexpected 3-bit crossing counts")

    rk_row_x, _ = exact_q_rref(row_x)
    rk_row_r, _ = exact_q_rref(row_r)
    rk_row_c, _ = exact_q_rref(row_c)
    rk_col_x, _ = exact_q_rref(col_x)
    rk_col_r, _ = exact_q_rref(col_r)
    rk_col_c, _ = exact_q_rref(col_c)
    rk_diag_x, _ = exact_q_rref(diag_x)
    rk_diag_r, _ = exact_q_rref(diag_r)
    rk_diag_c, _ = exact_q_rref(diag_c)

    rk_par_row, _ = exact_q_rref(par_row)
    rk_par_col, _ = exact_q_rref(par_col)
    rk_par_diag, _ = exact_q_rref(par_diag)

    ranks_over_q = {
        "col": {"C": rk_col_c, "R": rk_col_r, "X": rk_col_x},
        "diag": {"C": rk_diag_c, "R": rk_diag_r, "X": rk_diag_x},
        "row": {"C": rk_row_c, "R": rk_row_r, "X": rk_row_x},
    }
    expected_ranks = {
        "col": {"C": 8, "R": 64, "X": 64},
        "diag": {"C": 29, "R": 29, "X": 1},
        "row": {"C": 64, "R": 8, "X": 64},
    }
    if ranks_over_q != expected_ranks:
        raise ValueError(f"Q-rank mismatch: {ranks_over_q}")

    f2_collapse = {
        "C_mod2_f2_rank": exact_f2_rank(int_row_c),
        "R_mod2_f2_rank": exact_f2_rank(int_row_r),
        "R_plus_C_mod2_f2_rank": exact_f2_rank(int_row_rc),
        "X_f2_rank": exact_f2_rank(int_row_x),
        "mod2_all_4096_zero_sum": mod2_all_zero,
        "parity_tensor_q_ranks": {
            "col": rk_par_col,
            "diag": rk_par_diag,
            "row": rk_par_row,
        },
        "two_X_mod2_f2_rank": exact_f2_rank(int_row_2x),
    }

    r_a = [0, 0, 0, 0]
    r_b = [0, 1, 0, 1]
    c_b = [0, 0, 1, 1]
    if piece_r(*r_a) != 1 or piece_r(*r_b) != 1 or crossing3(*r_a) != 1 or crossing3(*r_b) != 0:
        raise ValueError("R single-piece collision witness failed")
    if piece_c(*r_a) != 1 or piece_c(*c_b) != 1 or crossing3(*r_a) != 1 or crossing3(*c_b) != 0:
        raise ValueError("C single-piece collision witness failed")
    if piece_r(*r_a) - piece_c(*r_a) != 0 or 2 * crossing3(*r_a) != 2:
        raise ValueError("Subtraction rule negative control failed")

    single_piece = {
        "c_alone_collision": {
            "X_a": crossing3(*r_a),
            "X_b": crossing3(*c_b),
            "input_a": r_a,
            "input_b": c_b,
            "shared_C": piece_c(*r_a),
        },
        "r_alone_collision": {
            "X_a": crossing3(*r_a),
            "X_b": crossing3(*r_b),
            "input_a": r_a,
            "input_b": r_b,
            "shared_R": piece_r(*r_a),
        },
        "retains_pieces_coefficients_and_rule": True,
        "wrong_combination_rule_subtraction": {
            "R_minus_C": piece_r(*r_a) - piece_c(*r_a),
            "input": r_a,
            "two_X": 2 * crossing3(*r_a),
        },
    }

    sig_pq = sigma3(4, 2)
    sig_qp = sigma3(2, 4)
    if sig_pq == sig_qp:
        raise ValueError("Expected sigma3 asymmetry at (4, 2)")

    value_counts = {"C": counts_c, "R": counts_r, "X": counts_x}
    signed_rank_sum = rk_row_r + rk_col_c
    nonneg_lb = rk_row_x
    if nonneg_lb != 64 or signed_rank_sum != 16:
        raise ValueError("Nonnegative vs signed rank-sum mismatch")

    primary_scope = {
        "comparison_class": "Entrywise nonnegative Q-valued 4-tensor pairs (R', C' >= 0) with row/column factorizations",
        "cost_measure": "Directional factor-rank sum rRow + rCol over Q",
        "task": "Exact positive-scale decomposition R' + C' = alpha * crossing3 on Block3^4 (alpha > 0)",
    }
    mirror_scope = {
        "comparison_class": "Entrywise nonnegative integer tensors R', C' >= 0 (ZeroSumFree natAddMonoid cone)",
        "cost_measure": "Directional factor-rank sum rRow + rCol where R' has row rank rRow and C' has column rank rCol",
        "task": "Decompose positive integer multiple alpha * crossingX = R' + C' on 3-bit tuples (alpha > 0)",
    }
    nonneg_obstruction = {
        "comparison_class": primary_scope["comparison_class"],
        "cost_measure": primary_scope["cost_measure"],
        "lower_bound": nonneg_lb,
        "monograph_mirror_scope": mirror_scope,
        "nonneg_rank_sum_lower_bound": nonneg_lb,
        "scope": primary_scope,
        "signed_c_col_rank": rk_col_c,
        "signed_r_row_rank": rk_row_r,
        "signed_rank_sum": signed_rank_sum,
        "task": primary_scope["task"],
    }

    crossing_kernel = {
        "abs_failure_count": abs_failures,
        "abs_failure_witness": first_abs_witness,
        "f2_rank_collapse": f2_collapse,
        "identity_all_4096_verified": True,
        "psi_factorization_all_4096_verified": psi_all_ok,
        "sigma3_asymmetry_witness": {
            "p_bits": bit3_str(4),
            "p_idx": 4,
            "q_bits": bit3_str(2),
            "q_idx": 2,
            "sigma_pq": sig_pq,
            "sigma_qp": sig_qp,
        },
        "single_piece_insufficiency": single_piece,
        "value_counts": value_counts,
    }

    return {
        "abs_failure_count": abs_failures,
        "abs_failure_witness": first_abs_witness,
        "crossing_kernel_3bit": crossing_kernel,
        "f2_rank_collapse": f2_collapse,
        "identity_checked_inputs": checked,
        "nonneg_rank_obstruction": nonneg_obstruction,
        "nonneg_rank_sum_lower_bound": nonneg_lb,
        "ranks_over_q": ranks_over_q,
        "signed_rank_sum": signed_rank_sum,
        "single_piece_insufficiency": single_piece,
        "value_counts": value_counts,
    }


# ---------------------------------------------------------------------------
# Part 2: Grouped Pieces A_0..A_t (Lemma 2, t=1 lambda=3 & t=2 lambda=6)
# ---------------------------------------------------------------------------


def num_blocks_3(lam: int) -> int:
    return (lam + 2) // 3


def poly_expand_rc(r_vec: list[int], c_vec: list[int]) -> list[int]:
    coeffs = [1]
    for rv, cv in zip(r_vec, c_vec):
        nxt = [0] * (len(coeffs) + 1)
        for idx, val in enumerate(coeffs):
            nxt[idx] += rv * val
            nxt[idx + 1] += cv * val
        coeffs = nxt
    return coeffs


def c_row_bits(lam: int, i: int) -> int:
    t = num_blocks_3(lam)
    return min(2 * lam, 4 * t + 3 * i)


def c_col_bits(lam: int, i: int) -> int:
    t = num_blocks_3(lam)
    return min(2 * lam, 7 * t - 3 * i)


def replay_grouped_pieces_lemma2() -> dict[str, Any]:
    f_cache = {v: Fraction(v, 1) for v in range(-4, 5)}
    f_zero = f_cache[0]

    # t = 1, lambda = 3 (64 x 64)
    lam1 = 3
    t1 = num_blocks_3(lam1)
    row_a1 = [[[f_zero] * 64 for _ in range(64)] for _ in range(t1 + 1)]
    col_a1 = [[[f_zero] * 64 for _ in range(64)] for _ in range(t1 + 1)]
    max_abs_1 = [0] * (t1 + 1)
    sum_ok_1 = True
    for x in range(8):
        for y in range(8):
            r_xy = (x << 3) | y
            for u in range(8):
                c_xu = (x << 3) | u
                for v in range(8):
                    r_uv = (u << 3) | v
                    c_yv = (y << 3) | v
                    rv = piece_r(x, y, u, v)
                    cv = piece_c(x, y, u, v)
                    coeffs = poly_expand_rc([rv], [cv])
                    if sum(coeffs) != 2 * crossing3(x, y, u, v):
                        sum_ok_1 = False
                    for idx, val in enumerate(coeffs):
                        if abs(val) > max_abs_1[idx]:
                            max_abs_1[idx] = abs(val)
                        qv = f_cache[val]
                        row_a1[idx][r_xy][r_uv] = qv
                        col_a1[idx][c_xu][c_yv] = qv

    t1_row_ranks = [exact_q_rref(mat)[0] for mat in row_a1]
    t1_col_ranks = [exact_q_rref(mat)[0] for mat in col_a1]
    t1_crow = [c_row_bits(lam1, i) for i in range(t1 + 1)]
    t1_ccol = [c_col_bits(lam1, i) for i in range(t1 + 1)]
    t1_csum = [t1_crow[i] + t1_ccol[i] for i in range(t1 + 1)]
    if t1_row_ranks != [8, 64] or t1_col_ranks != [64, 8] or not sum_ok_1:
        raise ValueError("t=1 Lemma 2 verification failed")

    # t = 2, lambda = 6 (4096 x 4096 via bipartite block support + exact_q_rref)
    lam2 = 6
    t2 = num_blocks_3(lam2)
    dim2 = 4096
    active_by_xy: list[list[tuple[int, int, int, int]]] = []
    for x in range(8):
        for y in range(8):
            entries: list[tuple[int, int, int, int]] = []
            xy_xor = x ^ y
            for u in range(8):
                v = xy_xor ^ u
                entries.append((u, v, piece_r(x, y, u, v), piece_c(x, y, u, v)))
            active_by_xy.append(entries)

    row_sparse: list[list[list[tuple[int, Fraction]]]] = [
        [[] for _ in range(dim2)] for _ in range(t2 + 1)
    ]
    col_sparse: list[list[list[tuple[int, Fraction]]]] = [
        [[] for _ in range(dim2)] for _ in range(t2 + 1)
    ]
    max_abs_2 = [0] * (t2 + 1)
    active_checked = 0
    sum_ok_2 = True

    for xy0 in range(64):
        x0 = xy0 >> 3
        y0 = xy0 & 7
        act0 = active_by_xy[xy0]
        for xy1 in range(64):
            x1 = xy1 >> 3
            y1 = xy1 & 7
            act1 = active_by_xy[xy1]
            x6 = (x0 << 3) | x1
            y6 = (y0 << 3) | y1
            r_row = (x6 << 6) | y6
            for u0, v0, r0, c0 in act0:
                for u1, v1, r1, c1 in act1:
                    active_checked += 1
                    u6 = (u0 << 3) | u1
                    v6 = (v0 << 3) | v1
                    r_col = (u6 << 6) | v6
                    c_row = (x6 << 6) | u6
                    c_col = (y6 << 6) | v6
                    a0 = r0 * r1
                    a1 = r0 * c1 + c0 * r1
                    a2 = c0 * c1
                    target = 4 if (x6 == v6 and y6 == u6) else 0
                    if a0 + a1 + a2 != target:
                        sum_ok_2 = False
                    if abs(a0) > max_abs_2[0]:
                        max_abs_2[0] = abs(a0)
                    if abs(a1) > max_abs_2[1]:
                        max_abs_2[1] = abs(a1)
                    if abs(a2) > max_abs_2[2]:
                        max_abs_2[2] = abs(a2)
                    if a0 != 0:
                        qa0 = f_cache[a0]
                        row_sparse[0][r_row].append((r_col, qa0))
                        col_sparse[0][c_row].append((c_col, qa0))
                    if a1 != 0:
                        qa1 = f_cache[a1]
                        row_sparse[1][r_row].append((r_col, qa1))
                        col_sparse[1][c_row].append((c_col, qa1))
                    if a2 != 0:
                        qa2 = f_cache[a2]
                        row_sparse[2][r_row].append((r_col, qa2))
                        col_sparse[2][c_row].append((c_col, qa2))

    t2_row_ranks = [block_sparse_q_rank(row_sparse[i], dim2) for i in range(t2 + 1)]
    t2_col_ranks = [block_sparse_q_rank(col_sparse[i], dim2) for i in range(t2 + 1)]
    t2_crow = [c_row_bits(lam2, i) for i in range(t2 + 1)]
    t2_ccol = [c_col_bits(lam2, i) for i in range(t2 + 1)]
    t2_csum = [t2_crow[i] + t2_ccol[i] for i in range(t2 + 1)]
    t2_binom = [int_comb(t2, i) for i in range(t2 + 1)]

    if (
        active_checked != 262144
        or not sum_ok_2
        or t2_row_ranks != [64, 960, 4096]
        or t2_col_ranks != [4096, 960, 64]
        or max_abs_2 != [1, 2, 1]
    ):
        raise ValueError("t=2 lambda=6 Lemma 2 verification failed")

    for i in range(t2 + 1):
        if max_abs_2[i] > t2_binom[i] or t2_csum[i] > 11 * t2:
            raise ValueError("Lemma 2 coefficient or bit-sum bound violated")
        if t2_row_ranks[i] > (1 << t2_crow[i]) or t2_col_ranks[i] > (1 << t2_ccol[i]):
            raise ValueError("Lemma 2 rank exceeded 2^c_bits")

    rho_q = Fraction(11, 12)
    return {
        "c_col_bits": t2_ccol,
        "c_row_bits": t2_crow,
        "c_sum_bound": 11 * t2,
        "col_ranks": t2_col_ranks,
        "lambda": lam2,
        "max_abs_by_i": max_abs_2,
        "rho": rat_json(rho_q),
        "rho_den": int(rho_q.denominator),
        "rho_num": int(rho_q.numerator),
        "row_ranks": t2_row_ranks,
        "sum_identity_holds": sum_ok_2,
        "t": t2,
        "t1_lambda3": {
            "binom_bounds": [int_comb(t1, i) for i in range(t1 + 1)],
            "c_col_bits": t1_ccol,
            "c_row_bits": t1_crow,
            "c_sum_bound": 11 * t1,
            "c_sum_by_i": t1_csum,
            "checked_inputs": 4096,
            "col_ranks": t1_col_ranks,
            "denom_scale": 1 << t1,
            "lambda": lam1,
            "max_abs_by_i": max_abs_1,
            "piece_count": t1 + 1,
            "row_ranks": t1_row_ranks,
            "sum_identity_holds": sum_ok_1,
            "t": t1,
        },
        "t2_lambda6": {
            "active_parity_inputs_checked": active_checked,
            "binom_bounds": t2_binom,
            "c_col_bits": t2_ccol,
            "c_row_bits": t2_crow,
            "c_sum_bound": 11 * t2,
            "c_sum_by_i": t2_csum,
            "col_ranks": t2_col_ranks,
            "denom_scale": 1 << t2,
            "lambda": lam2,
            "matrix_dim": dim2,
            "max_abs_by_i": max_abs_2,
            "piece_count": t2 + 1,
            "row_ranks": t2_row_ranks,
            "sum_identity_holds": sum_ok_2,
            "t": t2,
            "total_domain_inputs": dim2 * dim2,
        },
    }


# ---------------------------------------------------------------------------
# Part 3: Surrounding Finite Tensor Networks (PlanExpr) & Exact Subset-DP
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TensorFactor:
    wires: tuple[int, ...]
    table: dict[tuple[int, ...], int]

    def eval_at(self, assign: list[int]) -> int:
        key = tuple(assign[w] for w in self.wires)
        return self.table.get(key, 0)


@dataclass(frozen=True)
class TensorNet:
    wire_dims: tuple[int, ...]
    factors: tuple[TensorFactor, ...]


@dataclass(frozen=True)
class PlanLeaf:
    factor_idx: int


@dataclass(frozen=True)
class PlanMul:
    left: PlanNode
    right: PlanNode


@dataclass(frozen=True)
class PlanSumWire:
    sub: PlanNode
    wire: int


PlanNode = PlanLeaf | PlanMul | PlanSumWire


def _enumerate_assignments(wire_dims: tuple[int, ...]) -> list[list[int]]:
    acc: list[list[int]] = [[]]
    for dim in wire_dims:
        nxt: list[list[int]] = []
        for prefix in acc:
            for val in range(dim):
                nxt.append(prefix + [val])
        acc = nxt
    return acc


def eval_tensor_net(net: TensorNet) -> int:
    total = 0
    for assign in _enumerate_assignments(net.wire_dims):
        prod = 1
        for fac in net.factors:
            v = fac.eval_at(assign)
            if v == 0:
                prod = 0
                break
            prod *= v
        total += prod
    return total


def _collect_plan_stats(
    net: TensorNet, plan: PlanNode
) -> tuple[bool, list[int], list[int], set[int]]:
    if isinstance(plan, PlanLeaf):
        idx = plan.factor_idx
        if not _is_strict_int(idx) or idx < 0 or idx >= len(net.factors):
            return False, [], [], set()
        fw = set(net.factors[idx].wires)
        return True, [idx], [], fw
    if isinstance(plan, PlanMul):
        ok_l, fl, sl, wl = _collect_plan_stats(net, plan.left)
        ok_r, fr, sr, wr = _collect_plan_stats(net, plan.right)
        if not ok_l or not ok_r:
            return False, [], [], set()
        if (set(sl) & wr) or (set(sr) & wl):
            return False, [], [], set()
        return True, fl + fr, sl + sr, wl | wr
    if isinstance(plan, PlanSumWire):
        ok_s, fs, ss, ws = _collect_plan_stats(net, plan.sub)
        w = plan.wire
        if not ok_s or not _is_strict_int(w) or w < 0 or w >= len(net.wire_dims) or w in ss:
            return False, [], [], set()
        return True, fs, ss + [w], ws - {w}
    return False, [], [], set()


def check_complete_contraction_plan(net: TensorNet, plan: PlanNode) -> bool:
    if not _is_valid_tensor_net(net):
        return False
    ok, used_factors, summed_wires, open_wires = _collect_plan_stats(net, plan)
    if not ok or open_wires:
        return False
    expected_factors = list(range(len(net.factors)))
    expected_wires = list(range(len(net.wire_dims)))
    return sorted(used_factors) == expected_factors and sorted(summed_wires) == expected_wires


def _eval_plan_tensor(
    net: TensorNet, plan: PlanNode
) -> tuple[tuple[int, ...], dict[tuple[int, ...], int]]:
    if isinstance(plan, PlanLeaf):
        fac = net.factors[plan.factor_idx]
        wires = tuple(dict.fromkeys(fac.wires))
        if wires == fac.wires:
            return wires, dict(fac.table)
        # Multiple ports on one wire read the same coordinate.
        first = tuple(fac.wires.index(w) for w in wires)
        positions = tuple(wires.index(w) for w in fac.wires)
        diagonal: dict[tuple[int, ...], int] = {}
        for key, value in fac.table.items():
            projected = tuple(key[pos] for pos in first)
            if all(key[i] == projected[pos] for i, pos in enumerate(positions)):
                diagonal[projected] = value
        return wires, diagonal
    if isinstance(plan, PlanMul):
        wl, tl = _eval_plan_tensor(net, plan.left)
        wr, tr = _eval_plan_tensor(net, plan.right)
        merged_list: list[int] = list(wl)
        for w in wr:
            if w not in merged_list:
                merged_list.append(w)
        merged = tuple(merged_list)
        pos_l = [merged.index(w) for w in wl]
        pos_r = [merged.index(w) for w in wr]
        sub_dims = tuple(net.wire_dims[w] for w in merged)
        out: dict[tuple[int, ...], int] = {}
        for tup in _enumerate_assignments(sub_dims):
            kl = tuple(tup[p] for p in pos_l)
            vl = tl.get(kl, 0)
            if vl == 0:
                continue
            kr = tuple(tup[p] for p in pos_r)
            vr = tr.get(kr, 0)
            if vr == 0:
                continue
            out[tuple(tup)] = vl * vr
        return merged, out
    if isinstance(plan, PlanSumWire):
        ws, ts = _eval_plan_tensor(net, plan.sub)
        w = plan.wire
        if w not in ws:
            dim = net.wire_dims[w]
            return ws, {k: v * dim for k, v in ts.items()}
        w_pos = ws.index(w)
        rem_wires = tuple(x for idx, x in enumerate(ws) if idx != w_pos)
        out_sum: dict[tuple[int, ...], int] = {}
        for key, val in ts.items():
            rkey = key[:w_pos] + key[w_pos + 1 :]
            nxt_v = out_sum.get(rkey, 0) + val
            if nxt_v != 0:
                out_sum[rkey] = nxt_v
            elif rkey in out_sum:
                del out_sum[rkey]
        return rem_wires, out_sum
    raise TypeError("Unknown PlanNode")


def eval_plan(net: TensorNet, plan: PlanNode) -> int:
    if not check_complete_contraction_plan(net, plan):
        raise ValueError("Invalid contraction plan")
    open_w, tbl = _eval_plan_tensor(net, plan)
    if open_w:
        raise ValueError("Open wires remain after complete plan")
    return tbl.get((), 0)


def _unary_factor(wire: int, fn: Any) -> TensorFactor:
    return TensorFactor((wire,), {(val,): int(fn(val)) for val in range(8)})


def _psi_factor(w_k: int, w_p: int, w_q: int) -> TensorFactor:
    tbl: dict[tuple[int, ...], int] = {}
    for k in range(8):
        for p in range(8):
            for q in range(8):
                val = psi3(k, p, q)
                if val != 0:
                    tbl[(k, p, q)] = val
    return TensorFactor((w_k, w_p, w_q), tbl)


def _crossing_factor(wx: int, wy: int, wu: int, wv: int) -> TensorFactor:
    tbl: dict[tuple[int, ...], int] = {}
    for x in range(8):
        for y in range(8):
            tbl[(x, y, y, x)] = 1
    return TensorFactor((wx, wy, wu, wv), tbl)


def _is_valid_tensor_net(net: Any) -> bool:
    if not isinstance(net, TensorNet):
        return False
    if not isinstance(net.wire_dims, tuple):
        return False
    for dim in net.wire_dims:
        if not _is_strict_int(dim) or dim < 1:
            return False
    if not isinstance(net.factors, tuple):
        return False
    n_wires = len(net.wire_dims)
    for fac in net.factors:
        if not isinstance(fac, TensorFactor):
            return False
        if not isinstance(fac.wires, tuple) or not isinstance(fac.table, dict):
            return False
        for w in fac.wires:
            if not _is_strict_int(w) or w < 0 or w >= n_wires:
                return False
        arity = len(fac.wires)
        for key, val in fac.table.items():
            if not isinstance(key, tuple) or len(key) != arity or not _is_strict_int(val):
                return False
            for pos_idx, coord in enumerate(key):
                w_dim = net.wire_dims[fac.wires[pos_idx]]
                if not _is_strict_int(coord) or coord < 0 or coord >= w_dim:
                    return False
    return True


def build_concrete_k1_networks() -> tuple[TensorNet, TensorNet, PlanNode, TensorNet, PlanNode]:
    """Construct concrete 4-corner k=1 unsplit network and row/col branch networks + plans."""
    w0 = _unary_factor(0, lambda x: x + 1)
    w1 = _unary_factor(1, lambda y: 2 * y - 5)
    w2 = _unary_factor(2, lambda u: 4 - u)
    w3 = _unary_factor(3, lambda v: v * v - 2)
    unsplit_k1 = TensorNet((8, 8, 8, 8), (w0, w1, w2, w3, _crossing_factor(0, 1, 2, 3)))

    net_r = TensorNet((8, 8, 8, 8, 8), (w0, w1, w2, w3, _psi_factor(4, 0, 1), _psi_factor(4, 3, 2)))
    top_r = PlanSumWire(
        PlanSumWire(PlanMul(PlanMul(PlanLeaf(0), PlanLeaf(1)), PlanLeaf(4)), 0),
        1,
    )
    bot_r = PlanSumWire(
        PlanSumWire(PlanMul(PlanMul(PlanLeaf(2), PlanLeaf(3)), PlanLeaf(5)), 2),
        3,
    )
    plan_r: PlanNode = PlanSumWire(PlanMul(top_r, bot_r), 4)

    net_c = TensorNet((8, 8, 8, 8, 8), (w0, w1, w2, w3, _psi_factor(4, 0, 2), _psi_factor(4, 3, 1)))
    left_c = PlanSumWire(
        PlanSumWire(PlanMul(PlanMul(PlanLeaf(0), PlanLeaf(2)), PlanLeaf(4)), 0),
        2,
    )
    right_c = PlanSumWire(
        PlanSumWire(PlanMul(PlanMul(PlanLeaf(1), PlanLeaf(3)), PlanLeaf(5)), 1),
        3,
    )
    plan_c: PlanNode = PlanSumWire(PlanMul(left_c, right_c), 4)
    return unsplit_k1, net_r, plan_r, net_c, plan_c


def replay_surrounding_networks() -> dict[str, Any]:
    # k = 1 concrete 4-corner network
    unsplit_k1, net_r, plan_r, net_c, plan_c = build_concrete_k1_networks()
    w0, w1, w2, w3, _ = unsplit_k1.factors
    z_unsplit_k1 = eval_tensor_net(unsplit_k1)

    z_r = eval_plan(net_r, plan_r)
    z_c = eval_plan(net_c, plan_c)
    if (
        z_unsplit_k1 != -64752
        or z_r != -74424
        or z_c != -55080
        or z_r + z_c != 2 * z_unsplit_k1
        or plan_r == plan_c
    ):
        raise ValueError("k=1 surrounding network contraction failed")

    # k = 2 coupled 6-wire network sharing rail (2, 3)
    w4 = _unary_factor(4, lambda a: 3 * a + 1)
    w5 = _unary_factor(5, lambda b: 7 - 2 * b)
    b23_tbl: dict[tuple[int, ...], int] = {}
    for a in range(8):
        for b in range(8):
            val = (a + 1) * (b - 3) + (1 if (a ^ b) == 5 else 0)
            if val != 0:
                b23_tbl[(a, b)] = val
    b23 = TensorFactor((2, 3), b23_tbl)

    # Evaluate k=2 unsplit contraction (wires 0..5, crossings (0,1,2,3) and (2,3,4,5))
    z_unsplit_k2 = 0
    for a2 in range(8):
        for a3 in range(8):
            # X(w0,w1,w2,w3) = 1 iff w0=w3 and w1=w2; X(w2,w3,w4,w5) = 1 iff w2=w5 and w3=w4
            w0_v = a3
            w1_v = a2
            w4_v = a3
            w5_v = a2
            term = (
                w0.table[(w0_v,)]
                * w1.table[(w1_v,)]
                * w2.table[(a2,)]
                * w3.table[(a3,)]
                * w4.table[(w4_v,)]
                * w5.table[(w5_v,)]
                * b23_tbl.get((a2, a3), 0)
            )
            z_unsplit_k2 += term

    # Verify against full 6-wire TensorNet restricted to support
    unsplit_k2_net = TensorNet(
        (8, 8, 8, 8, 8, 8),
        (
            w0,
            w1,
            w2,
            w3,
            w4,
            w5,
            b23,
            _crossing_factor(0, 1, 2, 3),
            _crossing_factor(2, 3, 4, 5),
        ),
    )
    # Contract unsplit_k2_net via an unsplit PlanExpr to cross-verify z_unsplit_k2
    unsplit_k2_plan = PlanSumWire(
        PlanSumWire(
            PlanMul(
                PlanMul(PlanMul(PlanLeaf(2), PlanLeaf(3)), PlanLeaf(6)),
                PlanMul(
                    PlanSumWire(
                        PlanSumWire(PlanMul(PlanMul(PlanLeaf(0), PlanLeaf(1)), PlanLeaf(7)), 0),
                        1,
                    ),
                    PlanSumWire(
                        PlanSumWire(PlanMul(PlanMul(PlanLeaf(4), PlanLeaf(5)), PlanLeaf(8)), 4),
                        5,
                    ),
                ),
            ),
            2,
        ),
        3,
    )
    if eval_plan(unsplit_k2_net, unsplit_k2_plan) != z_unsplit_k2:
        raise ValueError("k=2 unsplit plan mismatch")

    # Build the 4 branch networks (wires 0..5, k1=6, k2=7) and 4 distinct elimination plans:
    # Factors: 0..5 = w0..w5, 6 = b23, 7 = top_psi_1, 8 = top_psi_2, 9 = bot_psi_1, 10 = bot_psi_2
    def make_k2_branch_net(top_col: bool, bot_col: bool) -> TensorNet:
        t1 = _psi_factor(6, 0, 2) if top_col else _psi_factor(6, 0, 1)
        t2 = _psi_factor(6, 3, 1) if top_col else _psi_factor(6, 3, 2)
        b1 = _psi_factor(7, 2, 4) if bot_col else _psi_factor(7, 2, 3)
        b2 = _psi_factor(7, 5, 3) if bot_col else _psi_factor(7, 5, 4)
        return TensorNet((8, 8, 8, 8, 8, 8, 8, 8), (w0, w1, w2, w3, w4, w5, b23, t1, t2, b1, b2))

    # RR: top row (0,1)->k1, bottom row (4,5)->k2, middle (2,3), then (k1,k2)
    plan_rr = PlanSumWire(
        PlanSumWire(
            PlanMul(
                PlanSumWire(
                    PlanSumWire(PlanMul(PlanMul(PlanLeaf(0), PlanLeaf(1)), PlanLeaf(7)), 0),
                    1,
                ),
                PlanMul(
                    PlanSumWire(
                        PlanSumWire(PlanMul(PlanMul(PlanLeaf(4), PlanLeaf(5)), PlanLeaf(10)), 4),
                        5,
                    ),
                    PlanSumWire(
                        PlanSumWire(
                            PlanMul(
                                PlanMul(PlanMul(PlanLeaf(2), PlanLeaf(3)), PlanLeaf(6)),
                                PlanMul(PlanLeaf(8), PlanLeaf(9)),
                            ),
                            2,
                        ),
                        3,
                    ),
                ),
            ),
            6,
        ),
        7,
    )

    # RC: top row (0,1)->k1, bottom col (4)->(2,k2) & (5)->(3,k2), then middle (2,3), then (k1,k2)
    plan_rc = PlanSumWire(
        PlanSumWire(
            PlanMul(
                PlanSumWire(
                    PlanSumWire(PlanMul(PlanMul(PlanLeaf(0), PlanLeaf(1)), PlanLeaf(7)), 0),
                    1,
                ),
                PlanSumWire(
                    PlanSumWire(
                        PlanMul(
                            PlanMul(
                                PlanMul(PlanLeaf(2), PlanSumWire(PlanMul(PlanLeaf(4), PlanLeaf(9)), 4)),
                                PlanMul(PlanLeaf(3), PlanSumWire(PlanMul(PlanLeaf(5), PlanLeaf(10)), 5)),
                            ),
                            PlanMul(PlanLeaf(6), PlanLeaf(8)),
                        ),
                        2,
                    ),
                    3,
                ),
            ),
            6,
        ),
        7,
    )

    # CR: top col (0)->(2,k1) & (1)->(3,k1), bottom row (4,5)->k2, then middle (2,3), then (k1,k2)
    plan_cr = PlanSumWire(
        PlanSumWire(
            PlanMul(
                PlanSumWire(
                    PlanSumWire(PlanMul(PlanMul(PlanLeaf(4), PlanLeaf(5)), PlanLeaf(10)), 4),
                    5,
                ),
                PlanSumWire(
                    PlanSumWire(
                        PlanMul(
                            PlanMul(
                                PlanMul(PlanLeaf(2), PlanSumWire(PlanMul(PlanLeaf(0), PlanLeaf(7)), 0)),
                                PlanMul(PlanLeaf(3), PlanSumWire(PlanMul(PlanLeaf(1), PlanLeaf(8)), 1)),
                            ),
                            PlanMul(PlanLeaf(6), PlanLeaf(9)),
                        ),
                        2,
                    ),
                    3,
                ),
            ),
            7,
        ),
        6,
    )

    # CC: left col (0,4)->(2,k1,k2) & right col (1,5)->(3,k1,k2), then join on (2,3,k1,k2)
    left_col_open2 = PlanMul(
        PlanLeaf(2),
        PlanMul(
            PlanSumWire(PlanMul(PlanLeaf(0), PlanLeaf(7)), 0),
            PlanSumWire(PlanMul(PlanLeaf(4), PlanLeaf(9)), 4),
        ),
    )
    right_col_open3 = PlanMul(
        PlanLeaf(3),
        PlanMul(
            PlanSumWire(PlanMul(PlanLeaf(1), PlanLeaf(8)), 1),
            PlanSumWire(PlanMul(PlanLeaf(5), PlanLeaf(10)), 5),
        ),
    )
    plan_cc = PlanSumWire(
        PlanSumWire(
            PlanSumWire(
                PlanSumWire(
                    PlanMul(PlanMul(left_col_open2, right_col_open3), PlanLeaf(6)),
                    2,
                ),
                3,
            ),
            6,
        ),
        7,
    )

    net_rr = make_k2_branch_net(False, False)
    net_rc = make_k2_branch_net(False, True)
    net_cr = make_k2_branch_net(True, False)
    net_cc = make_k2_branch_net(True, True)

    val_rr = eval_plan(net_rr, plan_rr)
    val_rc = eval_plan(net_rc, plan_rc)
    val_cr = eval_plan(net_cr, plan_cr)
    val_cc = eval_plan(net_cc, plan_cc)

    plans_k2 = [plan_rr, plan_rc, plan_cr, plan_cc]
    distinct_k2 = len({ repr(p) for p in plans_k2 }) == 4
    branch_list_k2 = [val_rr, val_rc, val_cr, val_cc]
    branch_sum_k2 = sum(branch_list_k2)

    if (
        z_unsplit_k2 != 95654408
        or branch_list_k2 != [247862464, -1206272, -59323568, 195285008]
        or branch_sum_k2 != 4 * z_unsplit_k2
        or not distinct_k2
    ):
        raise ValueError("k=2 coupled surrounding network contraction failed")

    return {
        "k1_4corner": {
            "all_plans_valid": True,
            "branch_c_scalar": z_c,
            "branch_r_scalar": z_r,
            "branch_scalars": [z_r, z_c],
            "branch_sum": z_r + z_c,
            "denom_scale": 2,
            "distinct_branch_trees": True,
            "exact_match": (z_r + z_c == 2 * z_unsplit_k1),
            "k": 1,
            "scaled_unsplit_scalar": 2 * z_unsplit_k1,
            "unsplit_scalar": z_unsplit_k1,
        },
        "k2_coupled": {
            "all_plans_valid": True,
            "branch_scalars": branch_list_k2,
            "branch_scalars_by_mode": {
                "CC": val_cc,
                "CR": val_cr,
                "RC": val_rc,
                "RR": val_rr,
            },
            "branch_sum": branch_sum_k2,
            "denom_scale": 4,
            "distinct_branch_trees": distinct_k2,
            "exact_match": (branch_sum_k2 == 4 * z_unsplit_k2),
            "k": 2,
            "scaled_unsplit_scalar": 4 * z_unsplit_k2,
            "unsplit_scalar": z_unsplit_k2,
        },
    }


# ---------------------------------------------------------------------------
# Part 3B: ContractionTree, Subset-DP Optimizer, Winning & Losing Families
# ---------------------------------------------------------------------------


TreeSpec = int | tuple["TreeSpec", "TreeSpec"]


def _validate_contraction_graph(
    n: int, edges: list[tuple[int, int, int]] | tuple[tuple[int, int, int], ...]
) -> None:
    if not _is_strict_int(n) or n < 1:
        raise ValueError("Contraction graph requires integer n >= 1")
    if not isinstance(edges, (list, tuple)):
        raise TypeError("edges must be a list or tuple of 3-tuples (u, v, d)")
    for edge in edges:
        if not isinstance(edge, (list, tuple)) or len(edge) != 3:
            raise ValueError("Each edge must be a 3-tuple (u, v, d)")
        u, v, d = edge
        if not (_is_strict_int(u) and _is_strict_int(v) and _is_strict_int(d)):
            raise ValueError(f"Edge entries must be strict integers, got {edge!r}")
        if u < 0 or u >= n or v < 0 or v >= n:
            raise ValueError(f"Edge vertex out of range 0..{n - 1}: {(u, v)}")
        if d < 1:
            raise ValueError(f"Edge dimension must satisfy d >= 1, got {d}")


def eval_tree_ops_and_peak(
    n: int, edges: list[tuple[int, int, int]], tree: TreeSpec
) -> tuple[bool, int, int, int]:
    """Validate binary ContractionTree on n nodes and return (valid, mask, ops, peak)."""
    _validate_contraction_graph(n, edges)

    def ext_dim(mask: int) -> int:
        prod = 1
        for u, v, d in edges:
            in_u = (mask >> u) & 1
            in_v = (mask >> v) & 1
            if in_u ^ in_v:
                prod *= d
        return prod

    def cross_dim(m1: int, m2: int) -> int:
        prod = 1
        for u, v, d in edges:
            b1 = ((m1 >> u) & 1) and ((m2 >> v) & 1)
            b2 = ((m2 >> u) & 1) and ((m1 >> v) & 1)
            if b1 or b2:
                prod *= d
        return prod

    def walk(node: TreeSpec) -> tuple[bool, int, int, int]:
        if isinstance(node, bool):
            return False, 0, 0, 0
        if isinstance(node, int):
            if node < 0 or node >= n:
                return False, 0, 0, 0
            return True, 1 << node, 0, 0
        if not isinstance(node, (tuple, list)) or len(node) != 2:
            return False, 0, 0, 0
        left, right = node
        ok_l, ml, ol, pl = walk(left)
        ok_r, mr, or_, pr = walk(right)
        if not ok_l or not ok_r or (ml & mr) != 0 or ml == 0 or mr == 0:
            return False, 0, 0, 0
        m = ml | mr
        em = ext_dim(m)
        cd = cross_dim(ml, mr)
        ops = ol + or_ + em * cd
        pk = max(pl, pr, em)
        return True, m, ops, pk

    ok, full_mask, total_ops, peak = walk(tree)
    if not ok or full_mask != (1 << n) - 1:
        return False, 0, 0, 0
    return True, full_mask, total_ops, peak


def subset_dp_min_ops_peak(
    n: int, edges: list[tuple[int, int, int]]
) -> dict[str, int]:
    """Exact subset-DP over all (2n-3)!! unordered binary contraction trees on n nodes."""
    _validate_contraction_graph(n, edges)
    if n == 1:
        return {
            "min_ops_any_tree": 0,
            "min_peak_any_tree": 0,
            "peak_at_min_ops": 0,
            "trees_checked": 1,
        }

    size = 1 << n
    ext = [1] * size
    all_pow2 = all(d > 0 and (d & (d - 1)) == 0 for u, v, d in edges if u != v)
    log_ext = [0] * size
    for u, v, d in edges:
        if u == v:
            continue
        bu = 1 << u
        bv = 1 << v
        both = bu | bv
        ld = d.bit_length() - 1
        for m in range(1, size):
            s = m & both
            if s == bu or s == bv:
                ext[m] *= d
                if all_pow2:
                    log_ext[m] += ld

    dp_ops = [0] * size
    dp_pk_at_min = [0] * size
    dp_min_pk = [0] * size
    trees = [0] * size
    for i in range(n):
        trees[1 << i] = 1

    by_pop: list[list[int]] = [[] for _ in range(n + 1)]
    for m in range(1, size):
        by_pop[m.bit_count()].append(m)

    sq_cache: dict[int, int] = {}
    for pop in range(2, n + 1):
        for m in by_pop[pop]:
            low = m & -m
            rest = m ^ low
            sub = rest
            em = ext[m]
            lm = log_ext[m]
            best_o: int | None = None
            best_po = 0
            best_mp: int | None = None
            tcnt = 0
            while True:
                m1 = sub | low
                m2 = m ^ m1
                if m2:
                    tcnt += trees[m1] * trees[m2]
                    if all_pow2:
                        step_ops = 1 << ((lm + log_ext[m1] + log_ext[m2]) >> 1)
                    else:
                        sq = (ext[m1] * ext[m2]) // em
                        cr = sq_cache.get(sq)
                        if cr is None:
                            cr = exact_isqrt(sq)
                            sq_cache[sq] = cr
                        step_ops = em * cr
                    co = dp_ops[m1] + dp_ops[m2] + step_ops
                    p1 = dp_pk_at_min[m1]
                    p2 = dp_pk_at_min[m2]
                    cpo = p1 if p1 >= p2 else p2
                    if em > cpo:
                        cpo = em
                    if best_o is None or co < best_o or (co == best_o and cpo < best_po):
                        best_o = co
                        best_po = cpo
                    mp1 = dp_min_pk[m1]
                    mp2 = dp_min_pk[m2]
                    cmpk = mp1 if mp1 >= mp2 else mp2
                    if em > cmpk:
                        cmpk = em
                    if best_mp is None or cmpk < best_mp:
                        best_mp = cmpk
                if sub == 0:
                    break
                sub = (sub - 1) & rest
            if best_o is None or best_mp is None:
                raise ValueError("Empty bipartition in subset_dp_min_ops_peak")
            dp_ops[m] = best_o
            dp_pk_at_min[m] = best_po
            dp_min_pk[m] = best_mp
            trees[m] = tcnt

    full = size - 1
    return {
        "min_ops_any_tree": dp_ops[full],
        "min_peak_any_tree": dp_min_pk[full],
        "peak_at_min_ops": dp_pk_at_min[full],
        "trees_checked": trees[full],
    }


def framed_unsplit_edges(d: int, dc: int, dd: int) -> list[tuple[int, int, int]]:
    return [
        (0, 3, 8),
        (1, 2, 8),
        (0, 4, d),
        (1, 4, d),
        (2, 5, d),
        (3, 5, d),
        (0, 6, d),
        (2, 6, d),
        (1, 7, d),
        (3, 7, d),
        (4, 6, dc),
        (6, 5, dc),
        (5, 7, dc),
        (7, 4, dc),
        (4, 5, dd),
        (6, 7, dd),
    ]


def framed_branch_edges(d: int, dc: int, dd: int, is_col: bool) -> list[tuple[int, int, int]]:
    med = (
        [(0, 8, 8), (2, 8, 8), (1, 9, 8), (3, 9, 8), (8, 9, 8)]
        if is_col
        else [(0, 8, 8), (1, 8, 8), (2, 9, 8), (3, 9, 8), (8, 9, 8)]
    )
    return med + framed_unsplit_edges(d, dc, dd)[2:]


def ladder_unsplit_edges(k: int, d: int = 2, q: int = 8) -> list[tuple[int, int, int]]:
    edges: list[tuple[int, int, int]] = [(0, 1, d)]
    for j in range(k):
        edges.extend(
            [
                (2 * (j + 1), 2 * (j + 1) + 1, d),
                (2 * j, 2 * (j + 1), d),
                (2 * j + 1, 2 * (j + 1) + 1, d),
                (2 * j, 2 * (j + 1) + 1, q),
                (2 * (j + 1), 2 * j + 1, q),
            ]
        )
    return edges


def ladder_branch_edges(
    k: int, sig: list[bool], d: int = 2, q: int = 8
) -> list[tuple[int, int, int]]:
    edges: list[tuple[int, int, int]] = [(2 * j, 2 * j + 1, d) for j in range(k + 1)]
    med_base = 2 * (k + 1)
    for j, is_col in enumerate(sig):
        m1 = med_base + 2 * j
        m2 = med_base + 2 * j + 1
        edges.extend([(2 * j, 2 * (j + 1), d), (2 * j + 1, 2 * (j + 1) + 1, d)])
        if not is_col:
            edges.extend(
                [
                    (2 * j, m1, q),
                    (2 * (j + 1), m1, q),
                    (2 * j + 1, m2, q),
                    (2 * (j + 1) + 1, m2, q),
                    (m1, m2, q),
                ]
            )
        else:
            edges.extend(
                [
                    (2 * j, m1, q),
                    (2 * j + 1, m1, q),
                    (2 * (j + 1), m2, q),
                    (2 * (j + 1) + 1, m2, q),
                    (m1, m2, q),
                ]
            )
    return edges


@dataclass(frozen=True)
class Terms:
    term_ids: tuple[str, ...]
    carrier_rule: str = ""
    cost_rule: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "carrier_rule": self.carrier_rule,
            "cost_rule": self.cost_rule,
            "term_ids": list(self.term_ids),
        }


def supplies_terms(supplied: Terms | dict[str, Any], holds_on: list[str] | tuple[str, ...]) -> bool:
    """Verify that supplied Terms cover every term identifier in holds_on."""
    if isinstance(supplied, Terms):
        raw_ids: Any = supplied.term_ids
        if not isinstance(supplied.carrier_rule, str) or not isinstance(supplied.cost_rule, str):
            return False
    elif isinstance(supplied, dict):
        raw_ids = supplied.get("term_ids")
        if "carrier_rule" in supplied and not isinstance(supplied["carrier_rule"], str):
            return False
        if "cost_rule" in supplied and not isinstance(supplied["cost_rule"], str):
            return False
    else:
        return False

    if not isinstance(raw_ids, (list, tuple)):
        return False
    if any(not isinstance(tid, str) or not tid.strip() for tid in raw_ids):
        return False
    if not isinstance(holds_on, (list, tuple)):
        return False
    if any(not isinstance(req, str) or not req.strip() for req in holds_on):
        return False
    allowed = set(raw_ids)
    return all(req in allowed for req in holds_on)


@dataclass(frozen=True)
class DecompCostLedger:
    branch_count: int
    max_coeff_abs: int
    coeff_bits: int
    branch_arith_ops: int
    peak_memory_entries: int
    reconstruction_ops: int
    total_arith_ops: int

    def to_dict(self) -> dict[str, int]:
        return {
            "branch_arith_ops": self.branch_arith_ops,
            "branch_count": self.branch_count,
            "coeff_bits": self.coeff_bits,
            "max_coeff_abs": self.max_coeff_abs,
            "peak_memory_entries": self.peak_memory_entries,
            "reconstruction_ops": self.reconstruction_ops,
            "total_arith_ops": self.total_arith_ops,
        }


def make_cost_ledger(
    branch_count: int,
    max_coeff_abs: int,
    branch_arith_ops: int,
    peak_memory_entries: int,
    reconstruction_ops: int,
) -> dict[str, int]:
    if not (
        _is_strict_int(branch_count)
        and _is_strict_int(max_coeff_abs)
        and _is_strict_int(branch_arith_ops)
        and _is_strict_int(peak_memory_entries)
        and _is_strict_int(reconstruction_ops)
    ):
        raise TypeError("make_cost_ledger requires strict integer fields")
    if (
        branch_count < 1
        or max_coeff_abs < 1
        or branch_arith_ops < 0
        or peak_memory_entries < 0
        or reconstruction_ops < 0
    ):
        raise ValueError("Invalid negative or zero count in make_cost_ledger")
    coeff_bits = max_coeff_abs.bit_length()
    return {
        "branch_arith_ops": branch_arith_ops,
        "branch_count": branch_count,
        "coeff_bits": coeff_bits,
        "max_coeff_abs": max_coeff_abs,
        "peak_memory_entries": peak_memory_entries,
        "reconstruction_ops": reconstruction_ops,
        "total_arith_ops": branch_arith_ops + reconstruction_ops,
    }


@dataclass(frozen=True)
class SemanticCert:
    unsplit_net: TensorNet
    denom_scale: int
    branches: tuple[tuple[int, TensorNet, PlanNode], ...]
    retains_pieces_and_rule: bool = True

    @property
    def target_net(self) -> TensorNet:
        return self.unsplit_net


def verify_semantic_cert(cert: SemanticCert | dict[str, Any]) -> bool:
    """Fail-closed semantic verifier recomputing unsplit and branch contractions from scratch."""
    if isinstance(cert, SemanticCert):
        unsplit_net: Any = cert.unsplit_net
        denom_scale: Any = cert.denom_scale
        branches: Any = cert.branches
        retains: Any = cert.retains_pieces_and_rule
    elif isinstance(cert, dict):
        unsplit_net = cert.get("unsplit_net")
        if unsplit_net is None:
            unsplit_net = cert.get("target_net")
        denom_scale = cert.get("denom_scale")
        branches = cert.get("branches")
        retains = cert.get(
            "retains_pieces_and_rule",
            cert.get("retains_pieces_coefficients_and_rule", True),
        )
    else:
        return False

    if not _is_valid_tensor_net(unsplit_net):
        return False
    if not _is_strict_int(denom_scale) or denom_scale < 1:
        return False
    if not isinstance(retains, bool) or retains is not True:
        return False
    if not isinstance(branches, (list, tuple)) or len(branches) < 1:
        return False

    try:
        target_val = eval_tensor_net(unsplit_net)
    except (TypeError, ValueError):
        return False

    weighted_sum = 0
    for item in branches:
        if not isinstance(item, (list, tuple)) or len(item) != 3:
            return False
        coeff, b_net, b_plan = item
        if not _is_strict_int(coeff) or not _is_valid_tensor_net(b_net):
            return False
        if not check_complete_contraction_plan(b_net, b_plan):
            return False
        try:
            b_val = eval_plan(b_net, b_plan)
        except (TypeError, ValueError):
            return False
        weighted_sum += coeff * b_val

    return bool(denom_scale * target_val == weighted_sum)


@dataclass(frozen=True)
class UpperResourceCert:
    family_name: str
    n_base_nodes: int
    base_edges: tuple[tuple[int, int, int], ...]
    base_tree: TreeSpec
    branch_specs: tuple[tuple[int, tuple[tuple[int, int, int], ...], TreeSpec], ...]
    ledger: DecompCostLedger | dict[str, int]
    outcome: str
    verdict: str = ""
    base_peak_tree: TreeSpec | None = None
    baseline_min_ops: int | None = None
    baseline_min_peak: int | None = None


def _extract_ledger_fields(ledger: Any) -> dict[str, int] | None:
    req_keys = (
        "branch_count",
        "max_coeff_abs",
        "coeff_bits",
        "branch_arith_ops",
        "peak_memory_entries",
        "reconstruction_ops",
        "total_arith_ops",
    )
    if isinstance(ledger, DecompCostLedger):
        raw = ledger.to_dict()
    elif isinstance(ledger, dict):
        raw = ledger
    else:
        return None
    out: dict[str, int] = {}
    for k in req_keys:
        if k not in raw or not _is_strict_int(raw[k]):
            return None
        out[k] = raw[k]
    return out


def verify_upper_resource_cert(cert: UpperResourceCert | dict[str, Any]) -> bool:
    """Fail-closed upper-bound resource verifier recomputing baseline and branch contraction trees."""
    if isinstance(cert, UpperResourceCert):
        family_name: Any = cert.family_name
        n_base: Any = cert.n_base_nodes
        base_edges: Any = cert.base_edges
        base_tree: Any = cert.base_tree
        branch_specs: Any = cert.branch_specs
        raw_ledger: Any = cert.ledger
        outcome: Any = cert.outcome
        verdict: Any = cert.verdict
        base_peak_tree: Any = cert.base_peak_tree
        claimed_base_ops: Any = cert.baseline_min_ops
        claimed_base_peak: Any = cert.baseline_min_peak
    elif isinstance(cert, dict):
        family_name = cert.get("family_name", "")
        n_base = cert.get("n_base_nodes")
        base_edges = cert.get("base_edges")
        base_tree = cert.get("base_tree")
        branch_specs = cert.get("branch_specs")
        raw_ledger = cert.get("ledger")
        outcome = cert.get("outcome")
        verdict = cert.get("verdict", "")
        base_peak_tree = cert.get("base_peak_tree")
        claimed_base_ops = cert.get("baseline_min_ops")
        claimed_base_peak = cert.get("baseline_min_peak")
    else:
        return False

    if not isinstance(family_name, str) or not family_name.strip():
        return False
    if not isinstance(outcome, str) or not isinstance(verdict, str):
        return False
    if not isinstance(base_edges, (list, tuple)):
        return False

    try:
        ok_base, _, base_ops, base_pk = eval_tree_ops_and_peak(
            n_base, [tuple(e) for e in base_edges], base_tree
        )
    except (TypeError, ValueError):
        return False
    if not ok_base:
        return False

    baseline_peak = base_pk
    if base_peak_tree is not None:
        try:
            ok_pk, _, _, alt_pk = eval_tree_ops_and_peak(
                n_base, [tuple(e) for e in base_edges], base_peak_tree
            )
        except (TypeError, ValueError):
            return False
        if not ok_pk:
            return False
        baseline_peak = min(base_pk, alt_pk)

    if claimed_base_ops is not None or claimed_base_peak is not None:
        minima = subset_dp_min_ops_peak(n_base, base_edges)
        if claimed_base_ops is not None and not (
            _is_strict_int(claimed_base_ops) and claimed_base_ops == base_ops == minima["min_ops_any_tree"]
        ):
            return False
        if claimed_base_peak is not None and not (
            _is_strict_int(claimed_base_peak) and claimed_base_peak == baseline_peak == minima["min_peak_any_tree"]
        ):
            return False

    if not isinstance(branch_specs, (list, tuple)) or len(branch_specs) < 1:
        return False

    sum_branch_ops = 0
    max_branch_peak = 0
    for spec in branch_specs:
        if not isinstance(spec, (list, tuple)) or len(spec) != 3:
            return False
        nb, eb, tb = spec
        if not isinstance(eb, (list, tuple)):
            return False
        try:
            ok_b, _, b_ops, b_pk = eval_tree_ops_and_peak(nb, [tuple(e) for e in eb], tb)
        except (TypeError, ValueError):
            return False
        if not ok_b:
            return False
        sum_branch_ops += b_ops
        if b_pk > max_branch_peak:
            max_branch_peak = b_pk

    led = _extract_ledger_fields(raw_ledger)
    if led is None:
        return False
    if led["branch_count"] != len(branch_specs):
        return False
    if led["max_coeff_abs"] < 1:
        return False
    if led["coeff_bits"] != led["max_coeff_abs"].bit_length():
        return False
    if led["branch_arith_ops"] != sum_branch_ops:
        return False
    if led["peak_memory_entries"] != max_branch_peak:
        return False
    if led["reconstruction_ops"] != led["branch_count"]:
        return False
    if led["total_arith_ops"] != led["branch_arith_ops"] + led["reconstruction_ops"]:
        return False

    tot_ops = led["total_arith_ops"]
    pk_mem = led["peak_memory_entries"]
    if outcome == "netSaving":
        if verdict not in ("", "SAVING_CERTIFIED"):
            return False
        return bool(tot_ops < base_ops and pk_mem < baseline_peak)
    if outcome == "savingCertified":
        if verdict not in ("", "SAVING_CERTIFIED"):
            return False
        return bool(tot_ops < base_ops and pk_mem <= baseline_peak)
    if outcome == "overheadDominates":
        if verdict not in ("", "SAVING_DISAPPEARS"):
            return False
        return bool(base_ops < tot_ops)
    if outcome == "neutralOrMixed":
        if verdict == "SAVING_CERTIFIED":
            return bool(tot_ops < base_ops or pk_mem < baseline_peak)
        if verdict == "SAVING_DISAPPEARS":
            return bool(base_ops <= tot_ops and baseline_peak <= pk_mem)
        return verdict in ("", "NEUTRAL_OR_MIXED")
    return False


@dataclass(frozen=True)
class ObstructionResourceCert:
    task: str
    comparison_class: str
    cost_measure: str
    lower_bound: int
    n_nodes: int | None = None
    edges: tuple[tuple[int, int, int], ...] | None = None
    min_peak_lower_bound: int = 0
    target_matrix: tuple[tuple[Fraction, ...], ...] | list[list[Fraction]] | None = None
    proposed_value: int | None = None
    obstructed: bool | None = None


def verify_obstruction_resource_cert(cert: ObstructionResourceCert | dict[str, Any]) -> bool:
    """Fail-closed obstruction verifier recomputing live subset-DP or exact Q-rank witnesses."""
    if isinstance(cert, ObstructionResourceCert):
        task: Any = cert.task
        comp_cls: Any = cert.comparison_class
        cost_m: Any = cert.cost_measure
        lb_val: Any = cert.lower_bound
        n_nodes: Any = cert.n_nodes
        edges: Any = cert.edges
        min_pk_lb: Any = cert.min_peak_lower_bound
        target_mat: Any = cert.target_matrix
        prop_val: Any = cert.proposed_value
        obstructed: Any = cert.obstructed
    elif isinstance(cert, dict):
        scope_d = cert.get("scope") if isinstance(cert.get("scope"), dict) else {}
        task = cert.get("task", scope_d.get("task"))
        comp_cls = cert.get("comparison_class", scope_d.get("comparison_class"))
        cost_m = cert.get("cost_measure", scope_d.get("cost_measure"))
        lb_val = cert.get("lower_bound", cert.get("claimed_min_ops"))
        n_nodes = cert.get("n_nodes")
        edges = cert.get("edges")
        min_pk_lb = cert.get("min_peak_lower_bound", cert.get("claimed_min_peak", 0))
        target_mat = cert.get("target_matrix")
        prop_val = cert.get("proposed_value")
        obstructed = cert.get("obstructed")
    else:
        return False

    if not (
        isinstance(task, str)
        and task.strip()
        and isinstance(comp_cls, str)
        and comp_cls.strip()
        and isinstance(cost_m, str)
        and cost_m.strip()
    ):
        return False
    if not _is_strict_int(lb_val) or lb_val < 0:
        return False
    if not _is_strict_int(min_pk_lb) or min_pk_lb < 0:
        return False

    if edges is not None:
        if target_mat is not None or n_nodes is None or not isinstance(edges, (list, tuple)):
            return False
        try:
            dp = subset_dp_min_ops_peak(n_nodes, [tuple(e) for e in edges])
        except (TypeError, ValueError):
            return False
        if lb_val > dp["min_ops_any_tree"] or min_pk_lb > dp["min_peak_any_tree"]:
            return False
    elif target_mat is not None:
        if n_nodes is not None or not isinstance(target_mat, (list, tuple)) or len(target_mat) < 1:
            return False
        try:
            mat_rows = [list(r) for r in target_mat]
            true_rank, _ = exact_q_rref(mat_rows)
        except (TypeError, ValueError):
            return False
        if lb_val > true_rank or min_pk_lb > 0:
            return False
    else:
        return False

    if prop_val is not None or obstructed is not None:
        if not _is_strict_int(prop_val) or prop_val < 0 or not isinstance(obstructed, bool):
            return False
        if obstructed != (prop_val < lb_val):
            return False

    return True


@dataclass(frozen=True)
class DualReframingCert:
    semantic: SemanticCert
    upper: UpperResourceCert | None = None
    obstruction: ObstructionResourceCert | None = None


def verify_dual_reframing_cert(cert: DualReframingCert | dict[str, Any]) -> bool:
    """Verify paired SemanticCert and UpperResourceCert / ObstructionResourceCert."""
    if isinstance(cert, DualReframingCert):
        sem: Any = cert.semantic
        up: Any = cert.upper
        obs: Any = cert.obstruction
    elif isinstance(cert, dict):
        sem = cert.get("semantic", cert.get("semantic_cert"))
        up = cert.get("upper", cert.get("upper_resource_cert"))
        obs = cert.get("obstruction", cert.get("obstruction_resource_cert"))
    else:
        return False

    if not verify_semantic_cert(sem):
        return False
    if up is None and obs is None:
        return False
    if up is not None:
        if not verify_upper_resource_cert(up):
            return False
        branches = sem.branches if isinstance(sem, SemanticCert) else sem["branches"]
        raw_ledger = up.ledger if isinstance(up, UpperResourceCert) else up["ledger"]
        ledger = _extract_ledger_fields(raw_ledger)
        if ledger is None or ledger["branch_count"] != len(branches):
            return False
        if ledger["max_coeff_abs"] != max(abs(coeff) for coeff, _, _ in branches):
            return False
    if obs is not None and not verify_obstruction_resource_cert(obs):
        return False

    if up is not None and obs is not None:
        up_n = up.n_base_nodes if isinstance(up, UpperResourceCert) else up.get("n_base_nodes")
        up_e = up.base_edges if isinstance(up, UpperResourceCert) else up.get("base_edges")
        ob_n = obs.n_nodes if isinstance(obs, ObstructionResourceCert) else obs.get("n_nodes")
        ob_e = obs.edges if isinstance(obs, ObstructionResourceCert) else obs.get("edges")
        if ob_e is not None:
            if up_n != ob_n:
                return False
            if [tuple(e) for e in up_e] != [tuple(e) for e in ob_e]:
                return False

    return True


@dataclass(frozen=True)
class Receipt:
    holds_on: tuple[str, ...]
    semantic: SemanticCert
    resource: UpperResourceCert | ObstructionResourceCert | DualReframingCert


def verify_receipt(
    supplied_terms: Terms | dict[str, Any], receipt: Receipt | dict[str, Any]
) -> bool:
    """Verify a Terms-scoped Receipt by checking supplies_terms and live certificate verifiers."""
    if isinstance(receipt, Receipt):
        holds_on: Any = receipt.holds_on
        sem: Any = receipt.semantic
        res: Any = receipt.resource
    elif isinstance(receipt, dict):
        holds_on = receipt.get("holds_on")
        sem = receipt.get("semantic")
        res = receipt.get("resource")
    else:
        return False

    if not supplies_terms(supplied_terms, holds_on):
        return False
    if isinstance(res, DualReframingCert):
        return bool(res.semantic == sem and verify_dual_reframing_cert(res))
    if isinstance(res, UpperResourceCert):
        return verify_dual_reframing_cert({"semantic": sem, "upper": res})
    if isinstance(res, ObstructionResourceCert):
        return verify_dual_reframing_cert({"semantic": sem, "obstruction": res})
    if not isinstance(res, dict):
        return False
    dual = "semantic" in res or "semantic_cert" in res
    upper = "branch_specs" in res or "n_base_nodes" in res
    obstruction = "lower_bound" in res or "claimed_min_ops" in res
    if sum((dual, upper, obstruction)) != 1:
        return False
    if dual:
        return bool(res.get("semantic", res.get("semantic_cert")) == sem and verify_dual_reframing_cert(res))
    return verify_dual_reframing_cert({"semantic": sem, "upper" if upper else "obstruction": res})


def replay_families_and_certificates(
    crossing_data: dict[str, Any], net_data: dict[str, Any]
) -> dict[str, Any]:
    framed_tree_r: TreeSpec = ((3, ((2, 5), (7, (6, ((1, 4), (0, 8)))))), 9)
    framed_tree_c: TreeSpec = ((3, ((1, 7), (5, (4, ((2, 6), (0, 8)))))), 9)

    framed_configs = [
        (32, 2, 4, "ops_and_memory", "netSaving"),
        (64, 2, 4, "ops_and_memory", "netSaving"),
        (128, 2, 32, "ops", "savingCertified"),
        (32, 2, 2, "memory", "neutralOrMixed"),
    ]
    winning_instances: list[dict[str, Any]] = []
    framed64_record: dict[str, Any] | None = None

    for d, dc, dd, cost_m, expected_outcome in framed_configs:
        u_edges = framed_unsplit_edges(d, dc, dd)
        r_edges = framed_branch_edges(d, dc, dd, False)
        c_edges = framed_branch_edges(d, dc, dd, True)

        unsplit_dp = subset_dp_min_ops_peak(8, u_edges)
        r_dp = subset_dp_min_ops_peak(10, r_edges)
        c_dp = subset_dp_min_ops_peak(10, c_edges)

        ok_r, _, tree_r_ops, tree_r_pk = eval_tree_ops_and_peak(10, r_edges, framed_tree_r)
        ok_c, _, tree_c_ops, tree_c_pk = eval_tree_ops_and_peak(10, c_edges, framed_tree_c)
        if not ok_r or not ok_c:
            raise ValueError("Invalid FramedCrossing8 branch tree")
        if tree_r_ops != r_dp["min_ops_any_tree"] or tree_c_ops != c_dp["min_ops_any_tree"]:
            raise ValueError("FramedCrossing8 explicit tree did not attain subset-DP minimum")

        signed_peak = max(tree_r_pk, tree_c_pk)
        ledger = make_cost_ledger(2, 1, tree_r_ops + tree_c_ops, signed_peak, 2)
        if cost_m == "ops_and_memory":
            if not (
                ledger["total_arith_ops"] < unsplit_dp["min_ops_any_tree"]
                and ledger["peak_memory_entries"] < unsplit_dp["min_peak_any_tree"]
            ):
                raise ValueError(f"Expected ops+memory saving on {(d, dc, dd)}")
        elif cost_m == "ops":
            if not (
                ledger["total_arith_ops"] < unsplit_dp["min_ops_any_tree"]
                and ledger["peak_memory_entries"] <= unsplit_dp["min_peak_any_tree"]
            ):
                raise ValueError(f"Expected ops saving on {(d, dc, dd)}")
        elif cost_m == "memory":
            if not (ledger["peak_memory_entries"] * 4 == unsplit_dp["min_peak_any_tree"]):
                raise ValueError(f"Expected 4x memory saving on {(d, dc, dd)}")

        inst = {
            "branch_c_min_ops": c_dp["min_ops_any_tree"],
            "branch_r_min_ops": r_dp["min_ops_any_tree"],
            "branch_trees_checked": r_dp["trees_checked"],
            "cost_measure": cost_m,
            "family": "FramedCrossing8",
            "ledger": ledger,
            "name": f"FramedCrossing8({d},{dc},{dd})",
            "ops_saved": unsplit_dp["min_ops_any_tree"] - ledger["total_arith_ops"],
            "outcome": expected_outcome,
            "params": {"D": d, "D_c": dc, "D_d": dd},
            "peak_reduction_ratio": rat_json(
                Fraction(unsplit_dp["min_peak_any_tree"], ledger["peak_memory_entries"])
            ),
            "unsplit": unsplit_dp,
            "verdict": "SAVING_CERTIFIED",
        }
        winning_instances.append(inst)
        if (d, dc, dd) == (64, 2, 4):
            framed64_record = inst

    if framed64_record is None:
        raise ValueError("Missing FramedCrossing8(64,2,4) record")

    # Losing Family 1: Ladder2x(k+1) for k = 1, 2, 3 at D=2, Q=8
    ladder_instances: list[dict[str, Any]] = []

    # k = 1 (unsplit |V|=4, signed |V|=6 via exact subset-DP)
    lad1_u = subset_dp_min_ops_peak(4, ladder_unsplit_edges(1))
    lad1_b0 = subset_dp_min_ops_peak(6, ladder_branch_edges(1, [False]))
    lad1_b1 = subset_dp_min_ops_peak(6, ladder_branch_edges(1, [True]))
    lad1_ledger = make_cost_ledger(
        2,
        1,
        lad1_b0["min_ops_any_tree"] + lad1_b1["min_ops_any_tree"],
        max(lad1_b0["peak_at_min_ops"], lad1_b1["peak_at_min_ops"]),
        2,
    )
    ladder_instances.append(
        {
            "branch_ops_list": [lad1_b0["min_ops_any_tree"], lad1_b1["min_ops_any_tree"]],
            "branch_trees_checked": lad1_b0["trees_checked"],
            "cost_measure": "ops_and_memory",
            "family": "Ladder2x(k+1)",
            "ledger": lad1_ledger,
            "name": "Ladder2x2(2,8)",
            "outcome": "overheadDominates",
            "params": {"D": 2, "Q": 8, "k": 1},
            "unsplit": lad1_u,
            "verdict": "SAVING_DISAPPEARS",
        }
    )

    # k = 2 (unsplit |V|=6, signed |V|=10 via exact subset-DP)
    lad2_u = subset_dp_min_ops_peak(6, ladder_unsplit_edges(2))
    lad2_sigs = [[False, False], [True, False], [False, True], [True, True]]
    lad2_b_dps = [subset_dp_min_ops_peak(10, ladder_branch_edges(2, s)) for s in lad2_sigs]
    lad2_ops_list = [d["min_ops_any_tree"] for d in lad2_b_dps]
    lad2_pk = max(d["peak_at_min_ops"] for d in lad2_b_dps)
    lad2_ledger = make_cost_ledger(4, 1, sum(lad2_ops_list), lad2_pk, 4)
    ladder_instances.append(
        {
            "branch_ops_list": lad2_ops_list,
            "branch_trees_checked": lad2_b_dps[0]["trees_checked"],
            "cost_measure": "ops_and_memory",
            "family": "Ladder2x(k+1)",
            "ledger": lad2_ledger,
            "name": "Ladder2x3(2,8)",
            "outcome": "overheadDominates",
            "params": {"D": 2, "Q": 8, "k": 2},
            "unsplit": lad2_u,
            "verdict": "SAVING_DISAPPEARS",
        }
    )

    # k = 3 (unsplit |V|=8 via exact subset-DP + verified 8 |V|=14 branch trees matching Lean)
    lad3_u = subset_dp_min_ops_peak(8, ladder_unsplit_edges(3))
    lad3_specs: list[tuple[list[bool], TreeSpec]] = [
        (
            [False, False, False],
            (7, ((((5, (4, ((((3, (2, ((0, 8), (1, 9)))), 10), 11)))), (6, 12)), 13))),
        ),
        (
            [True, False, False],
            (((0, 1), 8), (9, (3, (2, (11, (10, (5, (4, ((6, 12), (7, 13)))))))))),
        ),
        (
            [False, True, False],
            (((3, (2, ((0, 8), (1, 9)))), 10), (11, (5, (4, ((6, 12), (7, 13)))))),
        ),
        (
            [True, True, False],
            (((3, (2, (((0, 1), 8), 9))), 10), (11, (5, (4, ((6, 12), (7, 13)))))),
        ),
        (
            [False, False, True],
            (((5, (4, (((3, (2, ((0, 8), (1, 9)))), 10), 11))), 12), ((6, 7), 13)),
        ),
        (
            [True, False, True],
            (((5, (4, (((3, (2, (((0, 1), 8), 9))), 10), 11))), 12), ((6, 7), 13)),
        ),
        (
            [False, True, True],
            (((5, (4, (((3, (2, ((0, 8), (1, 9)))), 10), 11))), 12), ((6, 7), 13)),
        ),
        (
            [True, True, True],
            (((5, (4, (((3, (2, (((0, 1), 8), 9))), 10), 11))), 12), ((6, 7), 13)),
        ),
    ]
    lad3_ops_list: list[int] = []
    lad3_pk = 0
    for sig, btree in lad3_specs:
        ok_b, _, b_ops, b_pk = eval_tree_ops_and_peak(14, ladder_branch_edges(3, sig), btree)
        if not ok_b:
            raise ValueError(f"Invalid Ladder2x4 branch tree for {sig}")
        lad3_ops_list.append(b_ops)
        if b_pk > lad3_pk:
            lad3_pk = b_pk
    lad3_ledger = make_cost_ledger(8, 1, sum(lad3_ops_list), lad3_pk, 8)
    ladder_instances.append(
        {
            "branch_ops_list": lad3_ops_list,
            "branch_trees_verified": 8,
            "cost_measure": "ops_and_memory",
            "family": "Ladder2x(k+1)",
            "ledger": lad3_ledger,
            "name": "Ladder2x4(2,8)",
            "outcome": "overheadDominates",
            "params": {"D": 2, "Q": 8, "k": 3},
            "unsplit": lad3_u,
            "verdict": "SAVING_DISAPPEARS",
        }
    )

    for lad_inst in ladder_instances:
        if not (
            lad_inst["unsplit"]["min_ops_any_tree"] < lad_inst["ledger"]["total_arith_ops"]
            and lad_inst["unsplit"]["min_peak_any_tree"] < lad_inst["ledger"]["peak_memory_entries"]
        ):
            raise ValueError(f"Ladder instance did not lose as expected: {lad_inst['name']}")

    # Losing Family 2: SeriesCells for k = 2, 3 (naive 2^k global expansion vs cell-by-cell unsplit)
    base_u = framed64_record["unsplit"]
    single_branch_cell_ops = framed64_record["branch_r_min_ops"]
    series_instances: list[dict[str, Any]] = []
    for k_ser in (2, 3):
        b_cnt = 1 << k_ser
        unsplit_ser = {
            "min_ops_any_tree": k_ser * base_u["min_ops_any_tree"] + (k_ser - 1),
            "min_peak_any_tree": base_u["min_peak_any_tree"],
            "peak_at_min_ops": base_u["peak_at_min_ops"],
            "trees_checked": base_u["trees_checked"],
        }
        ser_branch_ops = b_cnt * (k_ser * single_branch_cell_ops + (k_ser - 1))
        ser_ledger = make_cost_ledger(
            b_cnt, 1, ser_branch_ops, framed64_record["ledger"]["peak_memory_entries"], b_cnt
        )
        if not (unsplit_ser["min_ops_any_tree"] < ser_ledger["total_arith_ops"]):
            raise ValueError(f"SeriesCells k={k_ser} did not lose as expected")
        series_instances.append(
            {
                "cost_measure": "ops",
                "family": "SeriesCells",
                "ledger": ser_ledger,
                "name": f"SeriesCells(k={k_ser},64,2,4)",
                "outcome": "overheadDominates",
                "params": {"D": 64, "D_c": 2, "D_d": 4, "k": k_ser},
                "unsplit": unsplit_ser,
                "verdict": "SAVING_DISAPPEARS",
            }
        )

    flat_losing_instances = ladder_instances + series_instances

    # Certificates & Terms-scoped Receipts verified via module-level fail-closed verifiers
    host_terms_obj = Terms(
        term_ids=("S0_lean_core_host", "finite_tensor_contraction_cost"),
        carrier_rule="Exact Int / QNonNeg finite arrays",
        cost_rule="Explicit DecompCostLedger and LowerBoundSpec triples",
    )
    host_terms = host_terms_obj.to_dict()

    unsplit_k1, net_r, plan_r, net_c, plan_c = build_concrete_k1_networks()
    semantic_cert_obj = SemanticCert(
        unsplit_net=unsplit_k1,
        denom_scale=2,
        branches=((1, net_r, plan_r), (1, net_c, plan_c)),
        retains_pieces_and_rule=True,
    )
    sem_ok = verify_semantic_cert(semantic_cert_obj)
    if not sem_ok:
        raise ValueError("Concrete SemanticCert failed verify_semantic_cert")

    k1_net = net_data["k1_4corner"]
    semantic_cert = {
        "branch_count": len(semantic_cert_obj.branches),
        "branch_evals": [
            {
                "coeff": 1,
                "plan_id": "concretePlanRow",
                "scalar": k1_net["branch_r_scalar"],
                "valid_plan": check_complete_contraction_plan(net_r, plan_r),
            },
            {
                "coeff": 1,
                "plan_id": "concretePlanCol",
                "scalar": k1_net["branch_c_scalar"],
                "valid_plan": check_complete_contraction_plan(net_c, plan_c),
            },
        ],
        "checked_domain_size": crossing_data["identity_checked_inputs"],
        "denom_scale": semantic_cert_obj.denom_scale,
        "exact_identity_verified": sem_ok,
        "reconstructed_scaled_scalar": k1_net["branch_sum"],
        "retains_pieces_coefficients_and_rule": semantic_cert_obj.retains_pieces_and_rule,
        "target_unsplit_scalar": k1_net["unsplit_scalar"],
        "verified": bool(sem_ok and k1_net["distinct_branch_trees"]),
    }

    framed64_unsplit_opt_tree: TreeSpec = (3, ((5, (2, (1, ((0, 4), 6)))), 7))
    framed64_unsplit_peak_tree: TreeSpec = (((3, 5), ((1, (0, 4)), (2, 6))), 7)
    f64_u_edges = tuple(framed_unsplit_edges(64, 2, 4))
    f64_r_edges = tuple(framed_branch_edges(64, 2, 4, False))
    f64_c_edges = tuple(framed_branch_edges(64, 2, 4, True))
    f64_ledger = framed64_record["ledger"]
    f64_unsplit = framed64_record["unsplit"]

    upper_f64_obj = UpperResourceCert(
        family_name="FramedCrossing8(64,2,4)",
        n_base_nodes=8,
        base_edges=f64_u_edges,
        base_tree=framed64_unsplit_opt_tree,
        branch_specs=((10, f64_r_edges, framed_tree_r), (10, f64_c_edges, framed_tree_c)),
        ledger=f64_ledger,
        outcome="netSaving",
        verdict="SAVING_CERTIFIED",
        base_peak_tree=framed64_unsplit_peak_tree,
        baseline_min_ops=f64_unsplit["min_ops_any_tree"],
        baseline_min_peak=f64_unsplit["min_peak_any_tree"],
    )
    upper_f64_ok = verify_upper_resource_cert(upper_f64_obj)
    upper_f64_cert = {
        "baseline_min_ops": f64_unsplit["min_ops_any_tree"],
        "baseline_min_peak": f64_unsplit["min_peak_any_tree"],
        "family_name": upper_f64_obj.family_name,
        "ledger": f64_ledger,
        "outcome": upper_f64_obj.outcome,
        "verdict": upper_f64_obj.verdict,
        "verified": upper_f64_ok,
    }
    holds_f64 = ["S0_lean_core_host", "finite_tensor_contraction_cost"]
    sup_f64 = supplies_terms(host_terms_obj, holds_f64)
    saving_dual_obj = DualReframingCert(semantic=semantic_cert_obj, upper=upper_f64_obj)
    saving_dual_ok = verify_dual_reframing_cert(saving_dual_obj)
    framed64_receipt_obj = Receipt(
        holds_on=tuple(holds_f64),
        semantic=semantic_cert_obj,
        resource=upper_f64_obj,
    )
    framed64_rec_ok = verify_receipt(host_terms_obj, framed64_receipt_obj)
    saving_cert = {
        "family": "FramedCrossing8",
        "holds_on": holds_f64,
        "name": "FramedCrossing8(64,2,4)",
        "receipt_verified": framed64_rec_ok,
        "semantic_cert": semantic_cert,
        "supplies_terms": sup_f64,
        "terms": host_terms,
        "upper_resource_cert": upper_f64_cert,
        "verdict": "SAVING_CERTIFIED",
        "verified": bool(sup_f64 and saving_dual_ok),
    }

    nn_obs = crossing_data["nonneg_rank_obstruction"]
    holds_nn = ["S0_lean_core_host"]
    sup_nn = supplies_terms(host_terms_obj, holds_nn)
    nn_obs_obj = ObstructionResourceCert(
        task=nn_obs["task"],
        comparison_class=nn_obs["comparison_class"],
        cost_measure=nn_obs["cost_measure"],
        lower_bound=nn_obs["lower_bound"],
        target_matrix=build_crossing_3bit_row_matrix(),
        proposed_value=nn_obs["signed_rank_sum"],
        obstructed=True,
    )
    nn_cert_ok = verify_obstruction_resource_cert(nn_obs_obj)
    nn_dual_ok = verify_dual_reframing_cert(
        DualReframingCert(semantic=semantic_cert_obj, obstruction=nn_obs_obj)
    )
    nn_receipt_ok = verify_receipt(
        host_terms_obj,
        Receipt(holds_on=tuple(holds_nn), semantic=semantic_cert_obj, resource=nn_obs_obj),
    )
    obstruction_cert = {
        "comparison_class": nn_obs["comparison_class"],
        "cost_measure": nn_obs["cost_measure"],
        "holds_on": holds_nn,
        "lower_bound": nn_obs["lower_bound"],
        "obstructed": True,
        "obstruction_resource_cert": {
            "comparison_class": nn_obs["comparison_class"],
            "cost_measure": nn_obs["cost_measure"],
            "lower_bound": nn_obs["lower_bound"],
            "obstructed": True,
            "proposed_value": nn_obs["signed_rank_sum"],
            "task": nn_obs["task"],
            "verified": nn_cert_ok,
        },
        "receipt_verified": nn_receipt_ok,
        "semantic_cert": semantic_cert,
        "signed_witness_cost": nn_obs["signed_rank_sum"],
        "supplies_terms": sup_nn,
        "task": nn_obs["task"],
        "terms": host_terms,
        "verified": bool(sup_nn and nn_dual_ok),
    }

    st_scope = {
        "comparison_class": "All 135,135 valid binary ContractionTree schedules on 8 nodes",
        "cost_measure": "Exact pairwise contraction treeOps and intermediate treePeak",
        "task": "Contract unsplit 8-node FramedCrossing8(64, 2, 4) tensor network",
    }
    st_obs_obj = ObstructionResourceCert(
        task=st_scope["task"],
        comparison_class=st_scope["comparison_class"],
        cost_measure=st_scope["cost_measure"],
        lower_bound=f64_unsplit["min_ops_any_tree"],
        n_nodes=8,
        edges=f64_u_edges,
        min_peak_lower_bound=f64_unsplit["min_peak_any_tree"],
    )
    st_ok = verify_obstruction_resource_cert(st_obs_obj)
    st_rec_ok = verify_receipt(
        host_terms_obj,
        Receipt(holds_on=tuple(holds_f64), semantic=semantic_cert_obj, resource=st_obs_obj),
    )
    single_tree_obstruction_cert = {
        "comparison_class": st_scope["comparison_class"],
        "cost_measure": st_scope["cost_measure"],
        "family_name": "FramedCrossing8(64,2,4)",
        "holds_on": holds_f64,
        "lower_bound": f64_unsplit["min_ops_any_tree"],
        "min_peak_lower_bound": f64_unsplit["min_peak_any_tree"],
        "n_nodes": 8,
        "receipt_verified": st_rec_ok,
        "scope": st_scope,
        "supplies_terms": sup_f64,
        "task": st_scope["task"],
        "terms": host_terms,
        "trees_checked": f64_unsplit["trees_checked"],
        "verified": bool(sup_f64 and st_ok),
    }

    lad1_inst = ladder_instances[0]
    lad1_unsplit_tree: TreeSpec = ((1, 2), (0, 3))
    lad1_tree_r: TreeSpec = (((0, 2), 4), ((1, 3), 5))
    lad1_tree_c: TreeSpec = (((0, 1), 4), ((2, 3), 5))
    lad1_upper_obj = UpperResourceCert(
        family_name="Ladder2x2(2,8)",
        n_base_nodes=4,
        base_edges=tuple(ladder_unsplit_edges(1)),
        base_tree=lad1_unsplit_tree,
        branch_specs=(
            (6, tuple(ladder_branch_edges(1, [False])), lad1_tree_r),
            (6, tuple(ladder_branch_edges(1, [True])), lad1_tree_c),
        ),
        ledger=lad1_inst["ledger"],
        outcome="overheadDominates",
        verdict="SAVING_DISAPPEARS",
        baseline_min_ops=lad1_inst["unsplit"]["min_ops_any_tree"],
        baseline_min_peak=lad1_inst["unsplit"]["min_peak_any_tree"],
    )
    lad1_ok = verify_upper_resource_cert(lad1_upper_obj)
    lad1_dual_ok = verify_dual_reframing_cert(
        DualReframingCert(semantic=semantic_cert_obj, upper=lad1_upper_obj)
    )
    lad1_rec_ok = verify_receipt(
        host_terms_obj,
        Receipt(holds_on=tuple(holds_f64), semantic=semantic_cert_obj, resource=lad1_upper_obj),
    )
    disappearing_saving_cert = {
        "family": "Ladder2x(k+1)",
        "holds_on": holds_f64,
        "name": "Ladder2x2(2,8)",
        "outcome": "overheadDominates",
        "receipt_verified": lad1_rec_ok,
        "semantic_cert": semantic_cert,
        "supplies_terms": sup_f64,
        "terms": host_terms,
        "upper_resource_cert": {
            "baseline_min_ops": lad1_inst["unsplit"]["min_ops_any_tree"],
            "baseline_min_peak": lad1_inst["unsplit"]["min_peak_any_tree"],
            "family_name": "Ladder2x2(2,8)",
            "ledger": lad1_inst["ledger"],
            "outcome": "overheadDominates",
            "verdict": "SAVING_DISAPPEARS",
            "verified": lad1_ok,
        },
        "verdict": "SAVING_DISAPPEARS",
        "verified": bool(sup_f64 and lad1_dual_ok),
    }

    concrete_dual_obj = DualReframingCert(
        semantic=semantic_cert_obj,
        upper=upper_f64_obj,
        obstruction=st_obs_obj,
    )
    concrete_dual_ok = verify_dual_reframing_cert(concrete_dual_obj)

    holds_dyn = ["S0_lean_core_host", "shared_matter_geometry_dynamics"]
    sup_dyn = supplies_terms(host_terms_obj, holds_dyn)
    dyn_receipt_ok = verify_receipt(
        host_terms_obj,
        Receipt(holds_on=tuple(holds_dyn), semantic=semantic_cert_obj, resource=upper_f64_obj),
    )
    if sup_dyn or dyn_receipt_ok:
        raise ValueError("Expected shared_matter_geometry_dynamics to lack supplied terms")

    all_certs_ok = bool(
        saving_cert["verified"]
        and obstruction_cert["verified"]
        and single_tree_obstruction_cert["verified"]
        and disappearing_saving_cert["verified"]
        and concrete_dual_ok
        and (not sup_dyn)
        and (not dyn_receipt_ok)
    )
    if not all_certs_ok:
        raise ValueError("Certificate verification failed")

    certificates = {
        "all_verified": all_certs_ok,
        "concrete_dual_cert": {
            "paired_edges_match": (upper_f64_obj.base_edges == st_obs_obj.edges),
            "paired_nodes_match": (upper_f64_obj.n_base_nodes == st_obs_obj.n_nodes),
            "verified": concrete_dual_ok,
        },
        "disappearing_saving_cert": disappearing_saving_cert,
        "obstruction_cert": obstruction_cert,
        "saving_cert": saving_cert,
        "single_tree_obstruction_cert": single_tree_obstruction_cert,
        "terms_scoped_receipts": {
            "dynamics_separate_negative_control": {
                "holds_on": holds_dyn,
                "supplies_terms": sup_dyn,
                "verified": dyn_receipt_ok,
            },
            "framed64_receipt": {
                "holds_on": holds_f64,
                "supplies_terms": sup_f64,
                "verified": saving_cert["receipt_verified"],
            },
            "host_terms": host_terms,
            "ladder_k4_receipt": {
                "holds_on": holds_f64,
                "supplies_terms": sup_f64,
                "verified": disappearing_saving_cert["receipt_verified"],
            },
            "nonneg_obstruction_receipt": {
                "holds_on": holds_nn,
                "lower_bound_value": nn_obs["lower_bound"],
                "obstructed": True,
                "proposed_value": nn_obs["signed_rank_sum"],
                "supplies_terms": sup_nn,
                "verified": obstruction_cert["receipt_verified"],
            },
        },
    }

    return {
        "certificates": certificates,
        "losing_families": {
            "Ladder2x(k+1)": {
                "bond_dims": {"D": 2, "Q": 8},
                "family_name": "Ladder2x(k+1)",
                "instances": ladder_instances,
            },
            "SeriesCells": {
                "base_cell": "FramedCrossing8(64,2,4)",
                "family_name": "SeriesCells",
                "instances": series_instances,
            },
            "instances": flat_losing_instances,
        },
        "winning_family": {
            "family_name": "FramedCrossing8",
            "instances": winning_instances,
        },
    }


# ---------------------------------------------------------------------------
# Part 4: Constructive Rational Party Pseudometrics
# ---------------------------------------------------------------------------


def _coerce_pseudometric_entry(val: Any) -> Fraction | None:
    if isinstance(val, bool) or val is None:
        return None
    if isinstance(val, Fraction):
        return val
    if _is_strict_int(val):
        return Fraction(val, 1)
    if isinstance(val, dict):
        if set(val.keys()) != {"den", "num"}:
            return None
        num = val["num"]
        den = val["den"]
        if not (_is_strict_int(num) and _is_strict_int(den)) or den <= 0:
            return None
        return Fraction(num, den)
    if isinstance(val, tuple) and len(val) == 2:
        num, den = val
        if not (_is_strict_int(num) and _is_strict_int(den)) or den <= 0:
            return None
        return Fraction(num, den)
    return None


def verify_party_pseudometric(
    parties: list[Any] | tuple[Any, ...], dist_matrix_or_fn: Any
) -> dict[str, Any]:
    """Verify exact [0, 1]-valued rational party pseudometric laws on a finite party list."""
    invalid_base: dict[str, Any] = {
        "at_most_one_verified": False,
        "bounded_zero_to_one_verified": False,
        "distance_matrix": [],
        "metric_separated": False,
        "non_separation_witness": None,
        "nonnegative_verified": False,
        "parties": [],
        "quotient_classes": [],
        "symmetry_verified": False,
        "triangle_inequality_verified": False,
        "valid": False,
        "well_typed_entries": False,
        "zero_diagonal_verified": False,
    }
    if not isinstance(parties, (list, tuple)) or len(parties) < 1:
        return invalid_base

    seen_typed: set[tuple[type, Any]] = set()
    seen_plain: set[Any] = set()
    for p in parties:
        if isinstance(p, bool):
            return invalid_base
        try:
            tp = (type(p), p)
            if tp in seen_typed or p in seen_plain:
                return invalid_base
            seen_typed.add(tp)
            seen_plain.add(p)
        except TypeError:
            return invalid_base

    k = len(parties)
    raw_rows: list[list[Any]] = []
    if callable(dist_matrix_or_fn):
        try:
            for u in parties:
                raw_rows.append([dist_matrix_or_fn(u, v) for v in parties])
        except Exception:
            return invalid_base
    elif isinstance(dist_matrix_or_fn, (list, tuple)):
        if len(dist_matrix_or_fn) != k:
            return invalid_base
        for r in dist_matrix_or_fn:
            if not isinstance(r, (list, tuple)) or len(r) != k:
                return invalid_base
            raw_rows.append(list(r))
    else:
        return invalid_base

    mat_q: list[list[Fraction]] = []
    for r in raw_rows:
        q_row: list[Fraction] = []
        for entry in r:
            q_val = _coerce_pseudometric_entry(entry)
            if q_val is None:
                return invalid_base
            q_row.append(q_val)
        mat_q.append(q_row)

    zero_q = Fraction(0, 1)
    one_q = Fraction(1, 1)
    zero_diag = all(mat_q[i][i] == zero_q for i in range(k))
    sym_ok = all(mat_q[i][j] == mat_q[j][i] for i in range(k) for j in range(k))
    nonneg_ok = all(zero_q <= mat_q[i][j] for i in range(k) for j in range(k))
    le_one_ok = all(mat_q[i][j] <= one_q for i in range(k) for j in range(k))
    bounded_ok = bool(nonneg_ok and le_one_ok)
    tri_ok = all(
        mat_q[i][w] <= mat_q[i][j] + mat_q[j][w]
        for i in range(k)
        for j in range(k)
        for w in range(k)
    )
    valid = bool(zero_diag and sym_ok and bounded_ok and tri_ok)
    mat_json = [[rat_json(q) for q in row] for row in mat_q]

    metric_sep = False
    non_sep: dict[str, Any] | None = None
    quotient_classes: list[list[Any]] = []
    if valid:
        metric_sep = all((mat_q[i][j] != zero_q) or (i == j) for i in range(k) for j in range(k))
        for i in range(k):
            for j in range(k):
                if i != j and mat_q[i][j] == zero_q:
                    non_sep = {"dist": rat_json(mat_q[i][j]), "u": parties[i], "v": parties[j]}
                    break
            if non_sep is not None:
                break
        visited_idx: set[int] = set()
        for i in range(k):
            if i in visited_idx:
                continue
            cls_idx = [j for j in range(k) if mat_q[i][j] == zero_q]
            for j in cls_idx:
                visited_idx.add(j)
            quotient_classes.append([parties[j] for j in cls_idx])

    return {
        "at_most_one_verified": le_one_ok,
        "bounded_zero_to_one_verified": bounded_ok,
        "distance_matrix": mat_json,
        "metric_separated": metric_sep,
        "non_separation_witness": non_sep,
        "nonnegative_verified": nonneg_ok,
        "parties": list(parties),
        "quotient_classes": quotient_classes,
        "symmetry_verified": sym_ok,
        "triangle_inequality_verified": tri_ok,
        "valid": valid,
        "well_typed_entries": True,
        "zero_diagonal_verified": zero_diag,
    }


def replay_party_pseudometrics() -> dict[str, Any]:
    parties = [0, 1, 2, 3]
    half = Fraction(1, 2)
    third = Fraction(1, 3)
    zero_q = Fraction(0, 1)
    one_q = Fraction(1, 1)

    def cut_row_01(p: int) -> bool:
        return p >= 2

    def cut_iso_2(p: int) -> bool:
        return p == 2

    def cut_diag_03(p: int) -> bool:
        return p in (1, 2)

    def dist(u: int, v: int) -> Fraction:
        d1 = zero_q if cut_row_01(u) == cut_row_01(v) else one_q
        d2 = zero_q if cut_iso_2(u) == cut_iso_2(v) else one_q
        return half * d1 + third * d2

    pm_verified = verify_party_pseudometric(parties, dist)
    if not pm_verified["valid"]:
        raise ValueError("Pseudometric law check failed")

    mat_json = pm_verified["distance_matrix"]
    zero_diag = pm_verified["zero_diagonal_verified"]
    sym_ok = pm_verified["symmetry_verified"]
    bounded_ok = pm_verified["bounded_zero_to_one_verified"]
    tri_ok = pm_verified["triangle_inequality_verified"]
    metric_sep = pm_verified["metric_separated"]
    non_sep = pm_verified["non_separation_witness"]
    quotient_classes = pm_verified["quotient_classes"]

    if metric_sep or non_sep != {"dist": {"den": 1, "num": 0}, "u": 0, "v": 1}:
        raise ValueError("Expected non-separated parties 0 and 1")

    crossing_wires = [(0, 3, 3), (1, 2, 3)]
    row_cut_bits = sum(cap for u, v, cap in crossing_wires if cut_row_01(u) != cut_row_01(v))
    diag_cut_bits = sum(cap for u, v, cap in crossing_wires if cut_diag_03(u) != cut_diag_03(v))
    if row_cut_bits != 6 or diag_cut_bits != 0:
        raise ValueError("Wire bit-length cut bound check failed")

    hub_bound = {
        "comparison_class": "Two-hub wire restrictions over Q induced by party bipartitions on {0, 1, 2, 3}",
        "cost_measure": "Total bit capacity wireBitLength across cut wires and induced rank lower bound 2^bits",
        "crossing_wires": [list(w) for w in crossing_wires],
        "diag_partner_cut_bits": diag_cut_bits,
        "diag_partner_cut_rank_lower_bound": 1 << diag_cut_bits,
        "row_cut_bits": row_cut_bits,
        "row_cut_rank_lower_bound": 1 << row_cut_bits,
        "task": "Evaluate two-hub wire restriction capacity across party bipartitions on 3-bit crossing wires",
    }

    row_pm = {
        "bounded_zero_to_one_verified": bounded_ok,
        "distance_matrix": mat_json,
        "key_distances": {
            "d_01": mat_json[0][1],
            "d_02": mat_json[0][2],
            "d_03": mat_json[0][3],
            "d_23": mat_json[2][3],
        },
        "metric_separated": metric_sep,
        "non_separation_witness": non_sep,
        "parties": parties,
        "quotient_classes": quotient_classes,
        "symmetry_verified": sym_ok,
        "triangle_inequality_verified": tri_ok,
        "zero_diagonal_verified": zero_diag,
    }

    return {
        "boundaries": {
            "lorentzian_or_backreaction_claimed": False,
            "nonconstructive_spectral_oracle_claimed": False,
        },
        "bounded_zero_to_one_verified": bounded_ok,
        "distance_matrix": mat_json,
        "hub_wire_lower_bound": hub_bound,
        "metric_separated": metric_sep,
        "non_separation_witness": non_sep,
        "parties": parties,
        "quotient_classes": quotient_classes,
        "row_crossing_pseudometric": row_pm,
        "symmetry_verified": sym_ok,
        "triangle_inequality_verified": tri_ok,
        "zero_diagonal_verified": zero_diag,
    }


# ---------------------------------------------------------------------------
# Part 5: DER-193 4-Guard Normalization, CMP-029 Compiler, Codec & Hadamard-CCZ
# ---------------------------------------------------------------------------


Literal = tuple[int, bool]
Clause = list[Literal]
CNF = list[Clause]
Poly = list[list[int]]


def _validate_poly(n: int, poly: Poly) -> None:
    if not _is_strict_int(n) or n < 0:
        raise ValueError(f"Invalid variable count n={n!r}")
    if not isinstance(poly, (list, tuple)):
        raise TypeError("Polynomial must be a list or tuple of monomials")
    for mono in poly:
        if not isinstance(mono, (list, tuple)):
            raise TypeError("Each monomial must be a list or tuple of variable indices")
        for idx in mono:
            if not _is_strict_int(idx) or idx < 0 or idx >= n:
                raise ValueError(f"Variable index {idx!r} out of range 0..{n - 1}")


def _validate_cnf(num_v: int, phi: CNF) -> None:
    if not _is_strict_int(num_v) or num_v < 0:
        raise ValueError(f"Invalid CNF variable count num_v={num_v!r}")
    if not isinstance(phi, (list, tuple)):
        raise TypeError("CNF must be a list or tuple of clauses")
    for cl in phi:
        if not isinstance(cl, (list, tuple)):
            raise TypeError("Clause must be a list or tuple of literals")
        for lit in cl:
            if not isinstance(lit, (list, tuple)) or len(lit) != 2:
                raise ValueError("Literal must be a 2-tuple (v_idx, pol)")
            v_idx, pol = lit
            if not _is_strict_int(v_idx) or v_idx < 0 or v_idx >= num_v or not isinstance(pol, bool):
                raise ValueError(f"Invalid CNF literal {lit!r} for num_v={num_v}")


def all_bool_vecs(k: int) -> list[list[bool]]:
    if not _is_strict_int(k) or k < 0:
        raise ValueError(f"Invalid Boolean vector length k={k!r}")
    vecs: list[list[bool]] = [[]]
    for _ in range(k):
        vecs = [[False] + v for v in vecs] + [[True] + v for v in vecs]
    return vecs


def eval_poly_f2(assign: list[bool], poly: Poly) -> bool:
    if not isinstance(assign, (list, tuple)) or any(not isinstance(b, bool) for b in assign):
        raise TypeError("assign must be a list or tuple of booleans")
    _validate_poly(len(assign), poly)
    acc = False
    for mono in poly:
        m_val = True
        for idx in mono:
            if not assign[idx]:
                m_val = False
                break
        if m_val:
            acc = not acc
    return acc


def poly_degree(poly: Poly) -> int:
    deg = 0
    for mono in poly:
        if len(mono) > deg:
            deg = len(mono)
    return deg


def der193_num_vars(n: int, poly: Poly) -> int:
    _validate_poly(n, poly)
    return n + 2 * len(poly)


def der193_cnf(n: int, poly: Poly) -> CNF:
    _validate_poly(n, poly)
    m = len(poly)
    y_clauses: CNF = []
    for j, mono in enumerate(poly):
        yv = n + j
        for v_idx in mono:
            y_clauses.append([(yv, False), (v_idx, True)])
        y_clauses.append([(yv, True)] + [(v_idx, False) for v_idx in mono])

    z_clauses: CNF = []
    for j in range(m):
        if j == 0:
            z_clauses.append([(n + m, False), (n, True)])
            z_clauses.append([(n + m, True), (n, False)])
        else:
            zv = n + m + j
            zp = n + m + j - 1
            yv = n + j
            z_clauses.extend(
                [
                    [(zv, False), (zp, True), (yv, True)],
                    [(zv, False), (zp, False), (yv, False)],
                    [(zv, True), (zp, False), (yv, True)],
                    [(zv, True), (zp, True), (yv, False)],
                ]
            )

    unit_clauses: CNF = [] if m == 0 else [[(n + 2 * m - 1, False)]]
    return y_clauses + z_clauses + unit_clauses


def count_cnf_models(num_v: int, phi: CNF) -> int:
    _validate_cnf(num_v, phi)
    cnt = 0
    for vec in all_bool_vecs(num_v):
        sat = True
        for cl in phi:
            cl_ok = False
            for v_idx, pol in cl:
                if vec[v_idx] == pol:
                    cl_ok = True
                    break
            if not cl_ok:
                sat = False
                break
        if sat:
            cnt += 1
    return cnt


def count_poly_zeros_and_signed_sum(n: int, poly: Poly) -> tuple[int, int]:
    _validate_poly(n, poly)
    zeros = 0
    for vec in all_bool_vecs(n):
        if not eval_poly_f2(vec, poly):
            zeros += 1
    return zeros, 2 * zeros - (1 << n)


def cnf_tensor_net(num_v: int, phi: CNF) -> TensorNet:
    _validate_cnf(num_v, phi)
    factors: list[TensorFactor] = []
    for cl in phi:
        wires_order: list[int] = []
        for v_idx, _ in cl:
            if v_idx not in wires_order:
                wires_order.append(v_idx)
        w_tup = tuple(wires_order)
        tbl: dict[tuple[int, ...], int] = {}
        for sub in _enumerate_assignments((2,) * len(w_tup)):
            val_map = {w_tup[idx]: bool(sub[idx]) for idx in range(len(w_tup))}
            if any(val_map[v_idx] == pol for v_idx, pol in cl):
                tbl[tuple(sub)] = 1
        factors.append(TensorFactor(w_tup, tbl))
    return TensorNet((2,) * num_v, tuple(factors))


def cnf_nodup(phi: CNF) -> bool:
    seen: list[Clause] = []
    for cl in phi:
        if cl in seen:
            return False
        seen.append(cl)
    return True


def cnf_all_occur(num_v: int, phi: CNF) -> bool:
    present = {v_idx for cl in phi for v_idx, _ in cl}
    return all(v in present for v in range(num_v))


def dedup_mono(mono: list[int]) -> list[int]:
    """Right-recursive duplicate removal matching SignedTensorCrossing.dedupMono."""
    if not isinstance(mono, (list, tuple)):
        raise TypeError("Monomial must be a list or tuple")
    acc: list[int] = []
    for v_idx in reversed(mono):
        if not _is_strict_int(v_idx) or v_idx < 0:
            raise ValueError(f"Invalid variable index {v_idx!r} in dedup_mono")
        if v_idx not in acc:
            acc.insert(0, v_idx)
    return acc


def dedup_poly(poly: Poly) -> Poly:
    if not isinstance(poly, (list, tuple)):
        raise TypeError("Polynomial must be a list or tuple")
    return [dedup_mono(mono) for mono in poly]


def occurring_vars(n: int, poly: Poly) -> list[int]:
    _validate_poly(n, poly)
    return [v for v in range(n) if any(v in mono for mono in poly)]


def compact_poly(occ_vars: list[int], poly: Poly) -> Poly:
    if not isinstance(occ_vars, (list, tuple)):
        raise TypeError("occ_vars must be a list or tuple")
    pos: dict[int, int] = {}
    for idx, v in enumerate(occ_vars):
        if not _is_strict_int(v) or v < 0 or v in pos:
            raise ValueError(f"Invalid or duplicate variable {v!r} in occ_vars")
        pos[v] = idx
    if not isinstance(poly, (list, tuple)):
        raise TypeError("poly must be a list or tuple")
    out: Poly = []
    for mono in poly:
        if not isinstance(mono, (list, tuple)):
            raise TypeError("Monomial must be a list or tuple")
        c_mono: list[int] = []
        for v in mono:
            if not _is_strict_int(v) or v not in pos:
                raise ValueError(f"Variable {v!r} absent from occ_vars in compact_poly")
            c_mono.append(pos[v])
        out.append(c_mono)
    return out


def compile_clause_4_to_3(next_var: int, cl: Clause) -> tuple[int, CNF]:
    if not _is_strict_int(next_var) or next_var < 0:
        raise ValueError(f"Invalid next_var={next_var!r}")
    if len(cl) > 4:
        raise ValueError(f"compile_clause_4_to_3 requires clause width <= 4, got {len(cl)}")
    if len(cl) == 4:
        l0, l1, l2, l3 = cl
        w = next_var
        return (
            w + 1,
            [
                [(w, False), l0, l1],
                [(w, True), (l0[0], not l0[1])],
                [(w, True), (l1[0], not l1[1])],
                [(w, True), l2, l3],
            ],
        )
    return next_var, [list(cl)]


def compile_width4_to_3_cnf(num_v: int, phi: CNF) -> tuple[int, CNF]:
    _validate_cnf(num_v, phi)
    cur_v = num_v
    out_clauses: CNF = []
    for cl in phi:
        cur_v, sub = compile_clause_4_to_3(cur_v, cl)
        out_clauses.extend(sub)
    return cur_v, out_clauses


def log_bit_width(x: int) -> int:
    if not _is_strict_int(x) or x < 0:
        raise ValueError("Non-negative integer required in log_bit_width")
    return x.bit_length()


def encode_fixed_bits(w: int, x: int) -> list[bool]:
    if not (_is_strict_int(w) and _is_strict_int(x)) or w < 0 or x < 0:
        raise ValueError("Invalid arguments to encode_fixed_bits")
    return [bool((x >> idx) & 1) for idx in range(w)]


def decode_fixed_bits(w: int, bits: list[bool], pos: int) -> tuple[int, int] | None:
    if pos + w > len(bits):
        return None
    val = 0
    for idx in range(w):
        if bits[pos + idx]:
            val |= 1 << idx
    return val, pos + w


def encode_unary_nat(w: int) -> list[bool]:
    if not _is_strict_int(w) or w < 0:
        raise ValueError("Invalid argument to encode_unary_nat")
    return [True] * w + [False]


def decode_unary_nat(bits: list[bool], pos: int) -> tuple[int, int] | None:
    w = 0
    cur = pos
    while cur < len(bits):
        if not bits[cur]:
            return w, cur + 1
        w += 1
        cur += 1
    return None


def encode_cnf_bits(k: int, num_v: int, phi: CNF) -> list[bool]:
    if not _is_strict_int(k) or k < 0:
        raise ValueError(f"Invalid width bound k={k!r} in encode_cnf_bits")
    _validate_cnf(num_v, phi)
    if any(len(cl) > k for cl in phi):
        raise ValueError(f"Clause width exceeds declared k={k} in encode_cnf_bits")
    w = log_bit_width(max(k, num_v))
    out: list[bool] = []
    out.extend(encode_unary_nat(w))
    out.extend(encode_fixed_bits(w, k))
    out.extend(encode_fixed_bits(w, num_v))
    for cl in phi:
        out.append(True)
        for v_idx, pol in cl:
            out.append(True)
            out.append(pol)
            out.extend(encode_fixed_bits(w, v_idx))
        out.append(False)
    out.append(False)
    return out


def decode_cnf_bits(bits: list[bool]) -> tuple[int, int, CNF] | None:
    if not isinstance(bits, (list, tuple)) or any(not isinstance(b, bool) for b in bits):
        return None
    bit_list = list(bits)
    u_res = decode_unary_nat(bit_list, 0)
    if u_res is None:
        return None
    w, pos = u_res
    k_res = decode_fixed_bits(w, bit_list, pos)
    if k_res is None:
        return None
    k, pos = k_res
    nv_res = decode_fixed_bits(w, bit_list, pos)
    if nv_res is None:
        return None
    num_v, pos = nv_res

    if k < 0 or num_v < 0 or w != log_bit_width(max(k, num_v)):
        return None

    clauses: CNF = []
    while True:
        if pos >= len(bit_list):
            return None
        tag_cl = bit_list[pos]
        pos += 1
        if not tag_cl:
            break
        cl: Clause = []
        while True:
            if pos >= len(bit_list):
                return None
            tag_lit = bit_list[pos]
            pos += 1
            if not tag_lit:
                break
            if len(cl) + 1 > k:
                return None
            if pos >= len(bit_list):
                return None
            pol = bit_list[pos]
            pos += 1
            v_res = decode_fixed_bits(w, bit_list, pos)
            if v_res is None:
                return None
            v_idx, pos = v_res
            if v_idx < 0 or v_idx >= num_v:
                return None
            cl.append((v_idx, pol))
        clauses.append(cl)

    if pos != len(bit_list):
        return None
    return k, num_v, clauses


def cnf_bits_length_upper_bound(k: int, num_v: int, num_clauses: int) -> int:
    if not (_is_strict_int(k) and _is_strict_int(num_v) and _is_strict_int(num_clauses)):
        raise TypeError("cnf_bits_length_upper_bound requires strict integers")
    if k < 0 or num_v < 0 or num_clauses < 0:
        raise ValueError("cnf_bits_length_upper_bound requires non-negative arguments")
    w = log_bit_width(max(k, num_v))
    return (3 * w + 2) + num_clauses * (k * (w + 2) + 2)


def guarded_signed_sum_with_3(
    solver3: Any, n: int, poly: Poly
) -> tuple[int, int, bool]:
    """3-branch guarded signed-sum evaluator matching SignedTensorCrossing.guardedSignedSumWith3."""
    _validate_poly(n, poly)
    p1 = dedup_poly(poly)
    occ = occurring_vars(n, p1)
    n_occ = len(occ)
    unused = n - n_occ
    p_norm = compact_poly(occ, p1)
    if len(p_norm) == 0:
        return (1 << n), 1, False
    num_v4 = der193_num_vars(n_occ, p_norm)
    phi4 = der193_cnf(n_occ, p_norm)
    num_v3, phi3 = compile_width4_to_3_cnf(num_v4, phi4)
    if num_v3 < 4:
        cnt = count_cnf_models(num_v3, phi3)
        val = (1 << unused) * (2 * cnt - (1 << n_occ))
        return val, (1 << num_v3) + 2, False
    bits = encode_cnf_bits(3, num_v3, phi3)
    cnt, steps = solver3(num_v3, phi3, bits)
    if not _is_strict_int(cnt) or not 0 <= cnt <= 1 << n_occ:
        raise ValueError("Solver count exceeds the normalized polynomial assignment range")
    if not _is_strict_int(steps) or steps < 0:
        raise ValueError("Solver step count must be a nonnegative integer")
    val = (1 << unused) * (2 * cnt - (1 << n_occ))
    return val, steps + 2, True


def hostile_promise_solver3(num_v3: int, phi3: CNF, bits: list[bool]) -> tuple[int, int]:
    """Promise-checking #3-SAT oracle that raises ValueError if any guard fails."""
    if num_v3 < 4:
        raise ValueError(f"Promise violated: num_v3={num_v3} < 4")
    if len(phi3) < 2:
        raise ValueError(f"Promise violated: len(phi3)={len(phi3)} < 2")
    if not cnf_nodup(phi3):
        raise ValueError("Promise violated: duplicate clauses in phi3")
    if any(len(c) > 3 for c in phi3):
        raise ValueError("Promise violated: clause width > 3 in phi3")
    if any(v_idx < 0 or v_idx >= num_v3 for c in phi3 for v_idx, _ in c):
        raise ValueError("Promise violated: out-of-range variable index in phi3")
    if not cnf_all_occur(num_v3, phi3):
        raise ValueError("Promise violated: unused variable in phi3")
    if decode_cnf_bits(bits) != (3, num_v3, phi3):
        raise ValueError("Promise violated: bit encoding roundtrip mismatch")
    return count_cnf_models(num_v3, phi3), 1 << num_v3


# Gaussian integers GI = (re, im) for Hadamard-CCZ cleared-denominator circuits
GI = tuple[int, int]


def gi_add(a: GI, b: GI) -> GI:
    return a[0] + b[0], a[1] + b[1]


def gi_mul(a: GI, b: GI) -> GI:
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def gi_conj(a: GI) -> GI:
    return a[0], -a[1]


def gi_mat_mul(a: list[list[GI]], b: list[list[GI]]) -> list[list[GI]]:
    dim = len(a)
    out: list[list[GI]] = []
    for i in range(dim):
        row: list[GI] = []
        for j in range(dim):
            acc: GI = (0, 0)
            for k in range(dim):
                acc = gi_add(acc, gi_mul(a[i][k], b[k][j]))
            row.append(acc)
        out.append(row)
    return out


def gi_check_scaled_unitary(scale_exp: int, mat: list[list[GI]]) -> bool:
    dim = len(mat)
    scale = 1 << scale_exp
    dag = [[gi_conj(mat[r][c]) for r in range(dim)] for c in range(dim)]
    prod = gi_mat_mul(dag, mat)
    for r in range(dim):
        for c in range(dim):
            expected = (scale, 0) if r == c else (0, 0)
            if prod[r][c] != expected:
                return False
    return True


def build_hadamard_diag_hadamard(n: int, poly: Poly) -> list[list[GI]]:
    dim = 1 << n
    vecs = all_bool_vecs(n)
    h_mat: list[list[GI]] = []
    for i in range(dim):
        row: list[GI] = []
        for j in range(dim):
            parity = (i & j).bit_count() & 1
            row.append((-1, 0) if parity else (1, 0))
        h_mat.append(row)
    d_mat: list[list[GI]] = [
        [
            ((-1, 0) if eval_poly_f2(vecs[r], poly) else (1, 0)) if r == c else (0, 0)
            for c in range(dim)
        ]
        for r in range(dim)
    ]
    return gi_mat_mul(gi_mat_mul(h_mat, d_mat), h_mat)


def book_head_poly(val0: bool, poly: Poly) -> Poly:
    out: Poly = []
    for mono in poly:
        if 0 in mono:
            if val0:
                out.append([v - 1 for v in mono if v != 0])
        else:
            out.append([v - 1 for v in mono])
    return out


def replay_der193_and_hadamard_bridges() -> tuple[dict[str, Any], dict[str, Any]]:
    def eval_fixture(n: int, poly: Poly) -> dict[str, Any]:
        nv4 = der193_num_vars(n, poly)
        phi4 = der193_cnf(n, poly)
        zeros, s_sum = count_poly_zeros_and_signed_sum(n, poly)
        m4 = count_cnf_models(nv4, phi4)
        tn_m4 = eval_tensor_net(cnf_tensor_net(nv4, phi4))
        max_w4 = max((len(c) for c in phi4), default=0)
        nd4 = cnf_nodup(phi4)
        ao4 = cnf_all_occur(nv4, phi4)
        bits4 = encode_cnf_bits(4, nv4, phi4)
        rt4 = decode_cnf_bits(bits4) == (4, nv4, phi4)

        nv3, phi3 = compile_width4_to_3_cnf(nv4, phi4)
        m3 = count_cnf_models(nv3, phi3)
        max_w3 = max((len(c) for c in phi3), default=0)
        nd3 = cnf_nodup(phi3)
        ao3 = cnf_all_occur(nv3, phi3)
        bits3 = encode_cnf_bits(3, nv3, phi3)
        rt3 = decode_cnf_bits(bits3) == (3, nv3, phi3)
        ub3 = cnf_bits_length_upper_bound(3, nv3, len(phi3))

        if (
            m4 != zeros
            or tn_m4 != m4
            or m3 != m4
            or s_sum != 2 * m4 - (1 << n)
            or not (rt4 and rt3 and nd4 and ao4 and nd3 and ao3)
            or max_w4 > 4
            or max_w3 > 3
            or len(bits3) > ub3
        ):
            raise ValueError(f"DER-193/CMP-029 fixture check failed on {poly}")

        return {
            "all_occur": ao4,
            "bit_length": len(bits4),
            "clauses": len(phi4),
            "cmp029_width3": {
                "all_occur": ao3,
                "bit_length": len(bits3),
                "bit_length_upper_bound": ub3,
                "clauses": len(phi3),
                "cnf_nodup": nd3,
                "encode_decode_roundtrip": rt3,
                "k": 3,
                "max_clause_width": max_w3,
                "models": m3,
                "num_vars": nv3,
            },
            "cnf_nodup": nd4,
            "encode_decode_roundtrip": rt4,
            "max_clause_width": max_w4,
            "models": m4,
            "n": n,
            "num_vars": nv4,
            "poly": poly,
            "signed_sum": s_sum,
            "tensor_contraction_models": tn_m4,
            "zeros": zeros,
        }

    x012_rec = eval_fixture(3, [[0, 1, 2]])
    mixed_rec = eval_fixture(3, [[0, 1, 2], [0, 1], [2]])

    emp_z, emp_s = count_poly_zeros_and_signed_sum(2, [])
    emp_phi = der193_cnf(2, [])
    empty_rec = {
        "clauses": len(emp_phi),
        "models": count_cnf_models(der193_num_vars(2, []), emp_phi),
        "n": 2,
        "num_vars": der193_num_vars(2, []),
        "poly": [],
        "signed_sum": emp_s,
        "zeros": emp_z,
    }

    cst_z, cst_s = count_poly_zeros_and_signed_sum(1, [[]])
    cst_phi = der193_cnf(1, [[]])
    const_rec = {
        "clauses": len(cst_phi),
        "models": count_cnf_models(der193_num_vars(1, [[]]), cst_phi),
        "n": 1,
        "num_vars": der193_num_vars(1, [[]]),
        "poly": [[]],
        "signed_sum": cst_s,
        "zeros": cst_z,
    }

    # Guard 1: dedup_00 and syntactic deg-4 collapse
    raw_00: Poly = [[0, 0]]
    ded_00 = dedup_poly(raw_00)
    raw_00_phi = der193_cnf(2, raw_00)
    ded_00_phi = der193_cnf(2, ded_00)
    _, ded_00_s = count_poly_zeros_and_signed_sum(2, ded_00)
    dedup_rec = {
        "clauses": len(ded_00_phi),
        "cnf_nodup": cnf_nodup(ded_00_phi),
        "dedup_poly": ded_00,
        "models": count_cnf_models(der193_num_vars(2, ded_00), ded_00_phi),
        "n": 2,
        "raw_cnf_nodup": cnf_nodup(raw_00_phi),
        "raw_poly": raw_00,
        "signed_sum": ded_00_s,
        "syntactic_deg4_collapse": {
            "dedup_degree": poly_degree(dedup_poly([[0, 0, 0, 0]])),
            "raw_degree": poly_degree([[0, 0, 0, 0]]),
            "raw_poly": [[0, 0, 0, 0]],
        },
    }
    if dedup_rec["raw_cnf_nodup"] or not dedup_rec["cnf_nodup"]:
        raise ValueError("Guard 1 dedup check failed")

    # Guard 2: unused variables & 2^unused scaling
    p_ao: Poly = [[0, 1, 2]]
    occ_5 = occurring_vars(5, p_ao)
    comp_5 = compact_poly(occ_5, p_ao)
    raw_phi_5 = der193_cnf(5, p_ao)
    comp_phi_3 = der193_cnf(len(occ_5), comp_5)
    m_raw_5 = count_cnf_models(der193_num_vars(5, p_ao), raw_phi_5)
    m_comp_3 = count_cnf_models(der193_num_vars(3, comp_5), comp_phi_3)
    _, s_raw_5 = count_poly_zeros_and_signed_sum(5, p_ao)
    _, s_comp_3 = count_poly_zeros_and_signed_sum(3, comp_5)
    unused_5 = 5 - len(occ_5)
    scale_5 = 1 << unused_5
    if m_raw_5 != scale_5 * m_comp_3 or s_raw_5 != scale_5 * s_comp_3:
        raise ValueError("Guard 2 scaling check failed")
    all_occur_rec = {
        "all_occur": cnf_all_occur(der193_num_vars(3, comp_5), comp_phi_3),
        "compact_poly": comp_5,
        "models_compact": m_comp_3,
        "models_raw": m_raw_5,
        "n_declared": 5,
        "n_occurring": len(occ_5),
        "n_unused": unused_5,
        "occurring_vars": occ_5,
        "poly": p_ao,
        "raw_all_occur": cnf_all_occur(der193_num_vars(5, p_ao), raw_phi_5),
        "scale_factor": scale_5,
        "signed_sum_compact": s_comp_3,
        "signed_sum_raw": s_raw_5,
    }
    if all_occur_rec["raw_all_occur"] or not all_occur_rec["all_occur"]:
        raise ValueError("Guard 2 all_occur check failed")

    # Guard 3 & 4: 3-branch guarded_signed_sum_with_3 against hostile promise solver
    b1_s, b1_steps, b1_called = guarded_signed_sum_with_3(hostile_promise_solver3, 2, [])
    b2_s, b2_steps, b2_called = guarded_signed_sum_with_3(hostile_promise_solver3, 1, [[0]])
    b3_s, _, b3_called = guarded_signed_sum_with_3(hostile_promise_solver3, 3, [[0, 1, 2]])
    b3m_s, _, b3m_called = guarded_signed_sum_with_3(
        hostile_promise_solver3, 3, [[0, 1, 2], [0, 1], [2]]
    )
    if (
        (b1_s, b1_steps, b1_called) != (4, 1, False)
        or (b2_s, b2_steps, b2_called) != (0, 10, False)
        or (b3_s, b3_called) != (6, True)
        or (b3m_s, b3m_called) != (-2, True)
    ):
        raise ValueError("guarded_signed_sum_with_3 check failed")

    guard3_cases = {
        "branch1_empty_poly": {
            "n": 2,
            "poly": [],
            "signed_sum": b1_s,
            "solver_called": b1_called,
            "steps": b1_steps,
        },
        "branch2_small_numv": {
            "n": 1,
            "num_vars_3": 3,
            "poly": [[0]],
            "signed_sum": b2_s,
            "solver_called": b2_called,
            "steps": b2_steps,
        },
        "branch3_promise_solver": {
            "n": 3,
            "num_vars_3": 6,
            "poly": [[0, 1, 2]],
            "promise_verified": True,
            "signed_sum": b3_s,
            "solver_called": b3_called,
        },
    }

    der193_bridge = {
        "all_occur": all_occur_rec,
        "cmp029_width3": {
            "all_occur": True,
            "cnf_nodup": True,
            "encode_decode_roundtrip": True,
            "k": 3,
            "mixed_counts": mixed_rec["cmp029_width3"],
            "models_preserved": True,
            "x012": x012_rec["cmp029_width3"],
        },
        "constant_monomial": const_rec,
        "dedup_00": dedup_rec,
        "empty_poly": empty_rec,
        "guard3_base_cases": guard3_cases,
        "guarded_signed_sum_with_3": {
            "branch1_empty_poly": guard3_cases["branch1_empty_poly"],
            "branch2_small_numv": guard3_cases["branch2_small_numv"],
            "branch3_mixed_counts": {
                "n": 3,
                "num_vars_3": 10,
                "poly": [[0, 1, 2], [0, 1], [2]],
                "promise_verified": True,
                "signed_sum": b3m_s,
                "solver_called": b3m_called,
            },
            "branch3_promise_solver": guard3_cases["branch3_promise_solver"],
            "hostile_promise_solver_all_passed": True,
        },
        "mixed_counts": mixed_rec,
        "x012": x012_rec,
    }

    # Hadamard-CCZ bridge & 128 degree-<=2 dichotomy
    u_ccz = build_hadamard_diag_hadamard(3, [[0, 1, 2]])
    u_mix = build_hadamard_diag_hadamard(3, [[0, 1, 2], [0, 1], [2]])
    amp_ccz = u_ccz[0][0]
    amp_mix = u_mix[0][0]
    unit_ccz = gi_check_scaled_unitary(6, u_ccz)
    unit_mix = gi_check_scaled_unitary(6, u_mix)
    if amp_ccz != (6, 0) or amp_mix != (-2, 0) or not (unit_ccz and unit_mix):
        raise ValueError("Hadamard-CCZ amplitude or unitarity check failed")

    deg2_basis: list[list[int]] = [[], [0], [1], [2], [0, 1], [0, 2], [1, 2]]
    vecs3 = all_bool_vecs(3)
    spectrum_hist: dict[str, int] = {}
    agree_ccz = 0
    all_div4 = True
    all_d3_zero = True

    def third_diff_at_zero(poly: Poly) -> bool:
        acc = False
        for vec in vecs3:
            if eval_poly_f2(vec, poly):
                acc = not acc
        return acc

    for mask in range(1 << len(deg2_basis)):
        q_poly = [deg2_basis[idx] for idx in range(len(deg2_basis)) if (mask >> idx) & 1]
        _, sq = count_poly_zeros_and_signed_sum(3, q_poly)
        key = str(sq)
        spectrum_hist[key] = spectrum_hist.get(key, 0) + 1
        if sq % 4 != 0:
            all_div4 = False
        if third_diff_at_zero(q_poly):
            all_d3_zero = False
        if all(eval_poly_f2(v, q_poly) == eval_poly_f2(v, [[0, 1, 2]]) for v in vecs3):
            agree_ccz += 1

    ccz_d3 = third_diff_at_zero([[0, 1, 2]])
    if not (all_div4 and all_d3_zero and ccz_d3 and agree_ccz == 0):
        raise ValueError("Degree-<=2 vs CCZ dichotomy check failed")

    bf_poly = book_head_poly(False, [[0, 1, 2]])
    bt_poly = book_head_poly(True, [[0, 1, 2]])
    _, bf_sum = count_poly_zeros_and_signed_sum(2, bf_poly)
    _, bt_sum = count_poly_zeros_and_signed_sum(2, bt_poly)
    if bf_sum != 4 or bt_sum != 2 or bf_sum + bt_sum != 6:
        raise ValueError("CCZ prefix booking split check failed")

    hadamard_ccz_bridge = {
        "ccz_booking_split": {
            "sum_matches_ccz": (bf_sum + bt_sum == x012_rec["signed_sum"]),
            "total_signed_sum": bf_sum + bt_sum,
            "x0_false_degree": poly_degree(bf_poly),
            "x0_false_poly": bf_poly,
            "x0_false_signed_sum": bf_sum,
            "x0_true_degree": poly_degree(bt_poly),
            "x0_true_poly": bt_poly,
            "x0_true_signed_sum": bt_sum,
        },
        "degree_le_2_dichotomy": {
            "agree_with_ccz_count": agree_ccz,
            "all_divisible_by_4": all_div4,
            "all_third_diff_zero": all_d3_zero,
            "ccz_third_diff_nonzero": ccz_d3,
            "polynomials_checked": 1 << len(deg2_basis),
            "spectrum_histogram": spectrum_hist,
        },
        "mixed_counts": {
            "amplitude_000": [amp_mix[0], amp_mix[1]],
            "amplitude_000_im": amp_mix[1],
            "amplitude_000_re": amp_mix[0],
            "clauses": mixed_rec["clauses"],
            "equals_signed_sum": (amp_mix == (mixed_rec["signed_sum"], 0)),
            "models": mixed_rec["models"],
            "n": 3,
            "poly": [[0, 1, 2], [0, 1], [2]],
            "scale_exponent": 6,
            "scaled_unitary": unit_mix,
            "signed_sum": mixed_rec["signed_sum"],
        },
        "x012": {
            "amplitude_000": [amp_ccz[0], amp_ccz[1]],
            "amplitude_000_im": amp_ccz[1],
            "amplitude_000_re": amp_ccz[0],
            "clauses": x012_rec["clauses"],
            "equals_signed_sum": (amp_ccz == (x012_rec["signed_sum"], 0)),
            "models": x012_rec["models"],
            "n": 3,
            "poly": [[0, 1, 2]],
            "scale_exponent": 6,
            "scaled_unitary": unit_ccz,
            "signed_sum": x012_rec["signed_sum"],
        },
    }
    return der193_bridge, hadamard_ccz_bridge


# ---------------------------------------------------------------------------
# Receipt Assembly & Deterministic CLI Entrypoint
# ---------------------------------------------------------------------------


def build_receipt() -> dict[str, Any]:
    crossing_data = replay_crossing_and_ranks()
    lemma2_data = replay_grouped_pieces_lemma2()
    net_data = replay_surrounding_networks()
    fam_cert_data = replay_families_and_certificates(crossing_data, net_data)
    pm_data = replay_party_pseudometrics()
    der193_bridge, hadamard_ccz_bridge = replay_der193_and_hadamard_bridges()

    payload: dict[str, Any] = {
        "abs_failure_count": crossing_data["abs_failure_count"],
        "abs_failure_witness": crossing_data["abs_failure_witness"],
        "all_checks_passed": True,
        "authority_effect": "None",
        "certificates": fam_cert_data["certificates"],
        "crossing_kernel_3bit": crossing_data["crossing_kernel_3bit"],
        "der193_bridge": der193_bridge,
        "f2_rank_collapse": crossing_data["f2_rank_collapse"],
        "grouped_pieces_lemma2": lemma2_data,
        "hadamard_ccz_bridge": hadamard_ccz_bridge,
        "identity_checked_inputs": crossing_data["identity_checked_inputs"],
        "losing_families": fam_cert_data["losing_families"],
        "module": "signed_tensor_reframing_replay",
        "nonneg_rank_obstruction": crossing_data["nonneg_rank_obstruction"],
        "nonneg_rank_sum_lower_bound": crossing_data["nonneg_rank_sum_lower_bound"],
        "party_pseudometric_witnesses": pm_data,
        "ranks_over_q": crossing_data["ranks_over_q"],
        "schema_version": "1.0.0",
        "scope_fence": {
            "does_not_support": (
                "Unconditional SAT runtime bounds, Boolean circuit separations, "
                "nonconstructive spectral-point cost oracles, Lorentzian spacetime "
                "geometry, or shared matter-geometry backreaction."
            ),
            "narrowest_claim": (
                "Checks exact 3-bit and 6-bit octonion crossing decompositions, "
                "Fraction RREF Q-ranks, nonnegative rank-sum >= 64 obstruction, "
                "k=1 and k=2 surrounding tensor-network contractions, subset-DP "
                "contraction cost ledgers on FramedCrossing8 vs Ladder2x(k+1) and "
                "SeriesCells, constructive rational party pseudometrics, dual "
                "certificates, and the 4-guard DER-193/CMP-029/Hadamard-CCZ bridge."
            ),
            "supports": (
                "Deterministic zero-float replay parity with "
                "Computation.SignedTensorCrossing and "
                "FromU0ToComputation.SignedTensorReframing."
            ),
        },
        "signed_rank_sum": crossing_data["signed_rank_sum"],
        "single_piece_insufficiency": crossing_data["single_piece_insufficiency"],
        "surrounding_network": net_data,
        "terms_and_hygiene": {
            "float_count": 0,
            "terminology": "terms",
        },
        "value_counts": crossing_data["value_counts"],
        "winning_family": fam_cert_data["winning_family"],
        "zero_float_mode": True,
    }
    return payload


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Deterministic zero-float replay for signed tensor reframing, "
            "subset-DP cost accounting, party pseudometrics, and DER-193 bridges."
        )
    )
    parser.add_argument(
        "--json",
        "--stdout",
        dest="emit_json",
        action="store_true",
        help="Emit deterministic LF JSON receipt to stdout without writing disk.",
    )
    parser.add_argument(
        "--write-receipt",
        nargs="?",
        const=True,
        default=False,
        help="Write deterministic LF JSON receipt to target receipt path.",
    )
    parser.add_argument(
        "--receipt",
        "--output",
        dest="receipt_path",
        type=Path,
        default=None,
        help="Override target receipt JSON path for --write-receipt or --check.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify target receipt exists, contains zero floats/CRs, and matches live recomputation.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if isinstance(args.write_receipt, str):
        target_path = Path(args.write_receipt)
    elif args.receipt_path is not None:
        target_path = args.receipt_path
    else:
        target_path = DEFAULT_RECEIPT_PATH

    if args.check:
        if not target_path.is_file():
            sys.stderr.write(f"Missing receipt for --check: {target_path}\n")
            return 1
        existing = target_path.read_bytes()
        if b"\r" in existing or not existing.endswith(b"\n"):
            sys.stderr.write(f"Receipt line-ending defect in {target_path}\n")
            return 1
        try:
            parse_json_strict_no_floats(existing)
        except (UnicodeDecodeError, ValueError) as exc:
            sys.stderr.write(f"Invalid or float-tainted receipt at {target_path}: {exc}\n")
            return 1
        expected = render_json(build_receipt()).encode("utf-8")
        if existing != expected:
            sys.stderr.write(f"Receipt byte mismatch at {target_path}\n")
            return 1
        if args.emit_json:
            sys.stdout.buffer.write(expected)
            sys.stdout.buffer.flush()
        return 0

    rendered = render_json(build_receipt())
    encoded = rendered.encode("utf-8")
    parse_json_strict_no_floats(encoded)

    should_write = bool(args.write_receipt) or (
        args.receipt_path is not None and not args.emit_json
    )
    if should_write:
        target_path.parent.mkdir(parents=True, exist_ok=True)
        target_path.write_text(rendered, encoding="utf-8", newline="\n")
        if args.emit_json:
            sys.stdout.buffer.write(encoded)
            sys.stdout.buffer.flush()
        return 0

    sys.stdout.buffer.write(encoded)
    sys.stdout.buffer.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
