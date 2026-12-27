#!/usr/bin/env python3
"""Exact checks for the tensor_geometry review package.

All arithmetic that is claimed exact uses int or fractions.Fraction.
No floats appear in any check. cos(120 deg) = -1/2 enters check (iv) as a
SUPPLIED rational input, labelled as such in the output.

Checks:
  (i)   M(2) built by the post's formula code equals the post's printed
        NumPy array, entry by entry (64/64).
  (ii)  Strassen's 7-term decomposition as printed in the post reproduces
        M(2) exactly over the integers.
  (iii) The post's Euclidean feasibility example: a=b=c=2/3 is feasible and
        gives phi(T) = 48 < 64 = phi(S); the AM-HM chain at a=b=c=2/3 and
        at a=b=c=3/8, in exact rationals.
  (iv)  Goemans-Williamson value on K3 is 9/4 (given cos120 = -1/2, supplied).
  (v)   The post's S/T flattening example: rank of Flat_axis(S) = 64 and
        rank of Flat_axis(T) = 129 for each axis, by exact sparse Gaussian
        elimination over the rationals (reproduces the post's printed
        "64 129" outputs).
  (vi)  The wire product W = D_{A,B}(2) kron D_{B,C}(2) kron D_{A,C}(2),
        built with the post's own Kronecker definition and flattening,
        compared with M(2): entry-level witnesses of inequality, and the
        permutation repair W[a][b][c] = M(2)[swap a][b][swap c] checked
        on all 64 entries, plus a census of all 8 within-axis bit-swap
        combinations and all 24^3 within-axis value permutations.

Exit code 0 iff every check passes.
"""

from fractions import Fraction
import itertools
import sys

FAILURES = []


def report(name, ok, detail=""):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f" -- {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)


# ---------------------------------------------------------------- M(2) data
# The post's printed NumPy array for M(2), transcribed verbatim as data.
M2_PRINTED = [
    [[1, 0, 0, 0],
     [0, 1, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0]],
    [[0, 0, 0, 0],
     [0, 0, 0, 0],
     [1, 0, 0, 0],
     [0, 1, 0, 0]],
    [[0, 0, 1, 0],
     [0, 0, 0, 1],
     [0, 0, 0, 0],
     [0, 0, 0, 0]],
    [[0, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 1, 0],
     [0, 0, 0, 1]],
]


def M_formula(n):
    """The post's general constructor: T[i*n+j, j*n+k, i*n+k] = 1."""
    T = {}
    for i in range(n):
        for j in range(n):
            for k in range(n):
                T[(i * n + j, j * n + k, i * n + k)] = 1
    return T


def dense_from_sparse(T, shape):
    return [[[T.get((a, b, c), 0) for c in range(shape[2])]
             for b in range(shape[1])] for a in range(shape[0])]


# ------------------------------------------------------------------ (i)
def check_i():
    formula = dense_from_sparse(M_formula(2), (4, 4, 4))
    same = sum(1 for a in range(4) for b in range(4) for c in range(4)
               if formula[a][b][c] == M2_PRINTED[a][b][c])
    report("(i) M(2): formula form == printed NumPy array", same == 64,
           f"{same}/64 entries agree")
    return formula


M2 = None  # set in main from check (i)


# ------------------------------------------------------------------ (ii)
def vec(*xs):
    return list(xs)


# Strassen's decomposition exactly as printed in the post (1-based e_i in the
# post become 0-based positions here). Each term is (u, v, w).
STRASSEN = [
    (vec(1, 0, 0, 1), vec(1, 0, 0, 1), vec(1, 0, 0, 1)),      # (e1+e4)^3
    (vec(0, 0, 1, 1), vec(1, 0, 0, 0), vec(0, 0, 1, -1)),     # (e3+e4),e1,(e3-e4)
    (vec(1, 0, 0, 0), vec(0, 1, 0, -1), vec(0, 1, 0, 1)),     # e1,(e2-e4),(e2+e4)
    (vec(0, 0, 0, 1), vec(-1, 0, 1, 0), vec(1, 0, 1, 0)),     # e4,(e3-e1),(e1+e3)
    (vec(1, 1, 0, 0), vec(0, 0, 0, 1), vec(-1, 1, 0, 0)),     # (e1+e2),e4,(e2-e1)
    (vec(-1, 0, 1, 0), vec(1, 1, 0, 0), vec(0, 0, 0, 1)),     # (e3-e1),(e1+e2),e4
    (vec(0, 1, 0, -1), vec(0, 0, 1, 1), vec(1, 0, 0, 0)),     # (e2-e4),(e3+e4),e1
]


def check_ii():
    total = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for (u, v, w) in STRASSEN:
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    total[a][b][c] += u[a] * v[b] * w[c]
    same = sum(1 for a in range(4) for b in range(4) for c in range(4)
               if total[a][b][c] == M2[a][b][c])
    report("(ii) Strassen 7-term decomposition reproduces M(2)", same == 64,
           f"{same}/64 entries agree, integer arithmetic")


# ------------------------------------------------------------------ (iii)
def check_iii():
    # Feasibility example: a=b=c=2/3, perimeter a+b+c = 2.
    a = b = c = Fraction(2, 3)
    feas = (a + b + c == 2 and a <= b + c and b <= a + c and c <= a + b
            and a >= 0 and b >= 0 and c >= 0)
    # 6a = 4 exactly, so 2^{6a} = 16 exactly (integer exponent).
    assert (6 * a).denominator == 1
    phi_T = 3 * 2 ** int(6 * a)
    phi_S = 64
    report("(iii-a) feasibility point a=b=c=2/3: phi(T)=48 < 64=phi(S)",
           feas and phi_T == 48 and phi_T < phi_S,
           f"a+b+c={a + b + c}, 2^(6a)={2 ** int(6 * a)}, phi(T)={phi_T}")

    # AM-HM chain: (1/a+1/b+1/c)^{-1} <= (a+b+c)/9 and s - inv >= 8s/9.
    for val, tag in [(Fraction(2, 3), "2/3"), (Fraction(3, 8), "3/8")]:
        x = y = z = val
        s = x + y + z
        inv = 1 / (1 / x + 1 / y + 1 / z)
        ok = inv <= s / 9 and (s - inv) >= 8 * s / 9
        detail = f"s={s}, (sum 1/a)^-1={inv}, s/9={s / 9}, s-inv={s - inv}, 8s/9={8 * s / 9}"
        if val == Fraction(3, 8):
            ok = ok and (s - inv) == 1 and 2 * s == Fraction(9, 4)
            detail += f", 2s={2 * s} (constraint tight, objective 9/4)"
        report(f"(iii-b) AM-HM chain at a=b=c={tag}", ok, detail)


# ------------------------------------------------------------------ (iv)
def check_iv():
    cos120 = Fraction(-1, 2)  # SUPPLIED exact value of cos(120 degrees).
    edge_sq = 2 - 2 * cos120            # ||u_i - u_j||^2 for unit vectors
    per_edge = Fraction(1, 4) * edge_sq
    total = 3 * per_edge
    report("(iv) Goemans-Williamson K3 value = 9/4 (cos120=-1/2 supplied)",
           edge_sq == 3 and per_edge == Fraction(3, 4) and total == Fraction(9, 4),
           f"||u_i-u_j||^2={edge_sq}, per edge={per_edge}, total={total}")


# ------------------------------------------------------------------ (v)
def diag_tensor(k, r):
    """The post's D(k, r): sparse dict form."""
    T = {}
    for i in range(r):
        T[(i,) * k] = 1
    return T, (r,) * k


def wire_tensor(axes, r):
    """D_J(r) for order-3: shape r on axes in `axes` (subset of {0,1,2}),
    1 elsewhere; entry 1 iff the J-coordinates are all equal."""
    shape = tuple(r if ax in axes else 1 for ax in range(3))
    T = {}
    for i in range(r):
        idx = tuple(i if ax in axes else 0 for ax in range(3))
        T[idx] = 1
    return T, shape


def direct_sum(T, shapeT, S, shapeS):
    """The post's direct_sum semantics, on sparse dicts."""
    shape = tuple(n + m for n, m in zip(shapeT, shapeS))
    out = dict(T)
    for (idx, v) in S.items():
        out[tuple(i + n for i, n in zip(idx, shapeT))] = v
    return out, shape


def flatten_rank(T, shape, axis):
    """Rank over Q of the flattening along `axis`, by exact sparse Gaussian
    elimination with Fraction entries. T is a sparse dict on 3 indices."""
    rows = {}
    for (idx, v) in T.items():
        r = idx[axis]
        col = tuple(idx[d] for d in range(3) if d != axis)
        rows.setdefault(r, {})[col] = Fraction(v)
    rank = 0
    pivots = []  # list of (pivot_col, row dict), kept in row-echelon form
    for r in sorted(rows):
        row = dict(rows[r])
        for (pc, prow) in pivots:
            if pc in row:
                factor = row[pc] / prow[pc]
                for cc, vv in prow.items():
                    row[cc] = row.get(cc, Fraction(0)) - factor * vv
                    if row[cc] == 0:
                        del row[cc]
        if row:
            pc = min(row)
            pivots.append((pc, row))
            rank += 1
    return rank


def check_v():
    r = 64
    S, shapeS = diag_tensor(3, r)
    D_AB, sAB = wire_tensor({0, 1}, r)
    D_AC, sAC = wire_tensor({0, 2}, r)
    D_BC, sBC = wire_tensor({1, 2}, r)
    T, shapeT = direct_sum(*direct_sum(D_AB, sAB, D_AC, sAC), D_BC, sBC)
    ok = shapeT == (129, 129, 129)
    details = [f"T shape={shapeT}"]
    for axis in range(3):
        rs = flatten_rank(S, shapeS, axis)
        rt = flatten_rank(T, shapeT, axis)
        ok = ok and rs == 64 and rt == 129
        details.append(f"axis {axis}: rank Flat(S)={rs}, rank Flat(T)={rt}")
    report("(v) S/T flattening ranks reproduce the post's '64 129' outputs",
           ok, "; ".join(details))


# ------------------------------------------------------------------ (vi)
def kron3(T, shapeT, S, shapeS):
    """The post's Kronecker product for order-3 tensors: composite index
    (i, i') flattens as i * m' + i' on each axis (row-major, as in np.kron
    and in the post's M(n) constructor)."""
    shape = tuple(n * m for n, m in zip(shapeT, shapeS))
    out = {}
    for (idxT, vT) in T.items():
        for (idxS, vS) in S.items():
            idx = tuple(i * m + j for i, j, m in zip(idxT, idxS, shapeS))
            out[idx] = vT * vS
    return out, shape


def swap_bits(x):
    """Swap the two bits of a 2-bit index: (hi, lo) -> (lo, hi)."""
    return (x % 2) * 2 + x // 2


def check_vi():
    D_AB, sAB = wire_tensor({0, 1}, 2)   # shape (2,2,1)
    D_BC, sBC = wire_tensor({1, 2}, 2)   # shape (1,2,2)
    D_AC, sAC = wire_tensor({0, 2}, 2)   # shape (2,1,2)
    W, shapeW = kron3(*kron3(D_AB, sAB, D_BC, sBC), D_AC, sAC)
    Wd = dense_from_sparse(W, shapeW)
    diffs = [(a, b, c) for a in range(4) for b in range(4) for c in range(4)
             if Wd[a][b][c] != M2[a][b][c]]
    wit1 = Wd[2][2][0] == 1 and M2[2][2][0] == 0
    wit2 = Wd[1][2][0] == 0 and M2[1][2][0] == 1
    report("(vi-a) wire product W != M(2) as arrays (literal reading)",
           shapeW == (4, 4, 4) and wit1 and wit2 and len(diffs) > 0,
           f"{len(diffs)}/64 entries differ; W[2][2][0]=1 vs M(2)[2][2][0]=0; "
           f"W[1][2][0]=0 vs M(2)[1][2][0]=1")

    # Permutation repair: W[a][b][c] == M(2)[swap a][b][swap c] on all entries?
    repair = all(Wd[a][b][c] == M2[swap_bits(a)][b][swap_bits(c)]
                 for a in range(4) for b in range(4) for c in range(4))
    report("(vi-b) repair: W[a][b][c] = M(2)[swap(a)][b][swap(c)] for all 64",
           repair, "bit-swap in axes A and C only; identity map elsewhere")

    # Census of all 8 within-axis bit-swap combinations.
    good_swaps = []
    for sa, sb, sc in itertools.product([False, True], repeat=3):
        fa = swap_bits if sa else (lambda x: x)
        fb = swap_bits if sb else (lambda x: x)
        fc = swap_bits if sc else (lambda x: x)
        if all(Wd[a][b][c] == M2[fa(a)][fb(b)][fc(c)]
               for a in range(4) for b in range(4) for c in range(4)):
            good_swaps.append((sa, sb, sc))
    report("(vi-c) bit-swap census: exactly one of 8 combinations repairs W",
           good_swaps == [(True, False, True)],
           f"working combinations (swapA, swapB, swapC): {good_swaps}")

    # Census of all 24^3 within-axis value permutations.
    count = 0
    for pa in itertools.permutations(range(4)):
        for pb in itertools.permutations(range(4)):
            for pc in itertools.permutations(range(4)):
                if all(Wd[a][b][c] == M2[pa[a]][pb[b]][pc[c]]
                       for a in range(4) for b in range(4) for c in range(4)):
                    count += 1
    report("(vi-d) S4^3 census: W is a within-axis permutation of M(2)",
           count > 0,
           f"{count} of 13824 permutation triples (pi_A, pi_B, pi_C) satisfy "
           f"W[a][b][c] = M(2)[pi_A(a)][pi_B(b)][pi_C(c)] for all entries; "
           f"the identity triple is not among them")


def main():
    global M2
    M2 = check_i()
    check_ii()
    check_iii()
    check_iv()
    check_v()
    check_vi()
    print()
    if FAILURES:
        print(f"{len(FAILURES)} check(s) FAILED: {FAILURES}")
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
