# SPDX-License-Identifier: Apache-2.0
"""Exact finite calculations for the OpenAI MUB bridge and circulant controls."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product

import exceptional
from product_ceilings import basis, probability, tensor, verify_bases

DIM = range(6)


def root_sum(phases):
    """Add powers of zeta_24 as integral coefficients modulo x^8 - x^4 + 1."""
    c = [0]*24
    for e in phases:
        c[e % 24] += 1
    for k in range(23, 7, -1):
        c[k-4] += c[k]
        c[k-8] -= c[k]
    return c[:8]


def inner(u, v):
    return root_sum(b-a for a, b in zip(u, v))


def flat_orthogonal(cols):
    return all(not any(inner(a, b)) for a, b in combinations(cols, 2))


def tao_bridges():
    carroll = [[x//8 for x in r] for r in exceptional.TAO_CHART]
    other = [[x//2 for x in r] for r in exceptional.TAO_CORNER]
    solutions = []
    for perm in permutations(DIM):
        for neg in (False, True):
            sign = -1 if neg else 1
            if all((carroll[perm[i]][perm[j]] - sign*other[i][j]) % 3 == 0 for i, j in product(DIM, repeat=2)):
                solutions.append(dict(perm=list(perm), negate_sign=neg))
    positive = sum(not s["negate_sign"] for s in solutions)
    fixes_zero = all(s["perm"][0] == 0 for s in solutions)
    witness = dict(perm=[0, 1, 2, 5, 4, 3], negate_sign=False) in solutions
    if (positive, len(solutions), fixes_zero, witness) != (10, 20, True, True):
        raise ValueError("Tao bridge permutation census")
    return dict(authority_effect="None", total_candidates_checked=1440, matching_bridges=len(solutions),
                positive_sign_bridges=positive, negative_sign_bridges=len(solutions)-positive,
                solutions=solutions, tao_perm_present=witness, all_fix_zero=fixes_zero)


def constructive():
    bases = [[tensor(u, v) for u, v in product(basis(2, s), basis(3, s))] for s in (None, 0, 1)]
    verify_bases(bases)
    res = [[probability(bases[0][0], v)-Fraction(1, 6) for v in group] for group in bases]
    wall = 1 - Fraction(6, 5)*sum(x*x for row in res for x in row)
    if any(sum(row) for row in res) or wall or any(e % 2 for col in bases[1] for e in col):
        raise ValueError("constructive product triple or identity-vector residuals")
    fourier = [[e//2 for e in col] for col in bases[1]]
    hits = checked = 0
    for tail in product(DIM, repeat=5):
        phases = (0, *tail)
        checked += 1
        hits += all(exceptional.squared_norm([x-y for x, y in zip(phases, v)]) == 6 for v in fourier)
    if hits:
        raise ValueError("sixth-root unbiased vector found")
    return dict(authority_effect="None", f2_kron_f3_in_z6=True, f2_kron_f3_is_hadamard=True,
                t0_is_exact_mub_triple=True, owe3527_residuals_at_e0=[str(x) for row in res for x in row],
                owe3527_bianchi_closures=[str(sum(row)) for row in res], owe3527_wall_at_e0=str(wall),
                mu6_vectors_checked=checked, mu6_vectors_unbiased_to_f2_kron_f3=hits)


def tao_fourier():
    tao = exceptional.TAO_CORNER
    squared = [[2*x for x in row] for row in tao]
    fourier = [[3*(i//3)*(j//3) + 2*(i%3)*(j%3) for j in DIM] for i in DIM]
    if not all(map(exceptional.hadamard, (tao, squared, fourier))):
        raise ValueError("non-Hadamard Fourier input")
    count = 0
    for plus in combinations(DIM, 3):
        for table, target in ((tao, 9), (fourier, 0)):
            phases = [sum((1 if r in plus else -1)*table[r][j] for r in DIM) for j in DIM]
            if exceptional.squared_norm(phases) != target:
                raise ValueError("balanced Tao/Fourier value")
        count += 1
    return dict(authority_effect="None", tao_is_hadamard=True, tao_square_is_hadamard=True,
                balanced_splits_checked=count, all_splits_raw_norm_sq_nine=True, raw_norm_sq=9,
                normalized_norm_sq=str(Fraction(9, 36)), f2_kron_f3_all_splits_vanish=True,
                obstructs_unrestricted_fourier_vanishing=True)


def symbolic_chart(offset):
    # A monomial carries a 24th-root coefficient and four Laurent exponents.
    def entry(c, r):
        exps = [0]*4
        if c >= 3 and r % 3:
            exps[offset+r%3-1] = 1
        phase = 8*(r%3)*(c%3) + 12*(c >= 3 and r >= 3)
        return (phase % 24, tuple(exps))
    return [[entry(c, r) for r in DIM] for c in DIM]


def shared_columns():
    left, right = symbolic_chart(0), symbolic_chart(2)
    if left[:3] != right[:3]:
        raise ValueError("symbolic shared columns differ")
    for i, j in product(DIM, repeat=2):
        if (i < 3) == (j < 3):
            continue
        sums = defaultdict(list)
        for (a, u), (b, v) in zip(left[i], right[j]):
            sums[tuple(y-x for x, y in zip(u, v))].append(b-a)
        if any(any(root_sum(phases)) for phases in sums.values()):
            raise ValueError("nonzero symbolic cross-block coefficient")
    points = [(0, 0), (0, 8), (8, 0), (3, 7), (11, 23), (5, 13)]
    charts = [[[(a+u[0]*x+u[1]*y) % 24 for a, u in col] for col in left] for x, y in points]
    if not all(flat_orthogonal(chart) for chart in charts):
        raise ValueError("non-Hadamard Fourier chart")
    pairs = 0
    for a, b in combinations_with_replacement(charts, 2):
        if a[:3] != b[:3] or inner(a[0], b[0]) != [6]+[0]*7:
            raise ValueError("Fourier charts lost their common column")
        for i, j in product(range(3), range(3, 6)):
            if any(inner(a[i], b[j])) or any(inner(a[j], b[i])):
                raise ValueError("nonzero grid cross-block entry")
        pairs += 1
    return dict(authority_effect="None", grid_points_checked=len(points), pairs_checked=pairs,
                shared_columns_count=3, all_points_exact_hadamard=True, all_points_mu_to_identity=True,
                grid_shared_cols_identical=True, grid_cross_blocks_zero=True, symbolic_shared_cols_identical=True,
                symbolic_cross_blocks_zero=True, any_pair_mutually_unbiased=False)


def circulant(signs):
    n = len(signs)
    return all(sum(signs[j]*signs[(j+k) % n] for j in range(n)) == 0 for k in range(1, n))


def two_circulant(a, b):
    # Signed adjoint blocks, using exponents in turns of 1/24.
    return [[(a if j < 3 else b)[(j-i) % 3] if i < 3 else
             (-b[(i-j) % 3] if j < 3 else 12-a[(i-j) % 3]) for j in DIM] for i in DIM]


def entry_179():
    counts = [sum(circulant(s) for s in product((-1, 1), repeat=n)) for n in range(1, 7)]
    real = sum(flat_orthogonal(two_circulant(s[:3], s[3:])) for s in product((0, 12), repeat=6))
    complex_checks = [flat_orthogonal(two_circulant(a, b)) for a, b in
                      [((0, 0, 8), (0, 0, 8)), ((0, 0, 6), (0, 0, 12))]]
    if (counts != [2, 0, 0, 8, 0, 0] or real or not all(complex_checks)
            or not all(map(circulant, ((1,), (-1, 1, 1, 1))))):
        raise ValueError("circulant enumeration or contrast witness failed")
    return dict(authority_effect="None", **{f"order{i}_count": n for i, n in enumerate(counts, 1)},
                order1_witness_valid=True, order4_witness_valid=True, order6_vectors_checked=64,
                real_two_circulant_order6_count=real, complex_two_circulant_z6_valid=complex_checks[0],
                complex_two_circulant_zi_valid=complex_checks[1])


def terms():
    minus_lo, minus_hi, plus_lo, plus_hi = [Fraction(x, 10**17) for x in
        (17079113398914560, 17079113398914562, 17755863007573567, 17755863007573569)]
    gap = 24 - 120*plus_hi
    if not (Fraction(1, 6) < minus_lo < minus_hi < plus_lo < plus_hi and gap > 0 and gap**2 > 6):
        raise ValueError("floor ordering does not hold")
    # External Lean and binary64 terms are source metadata. The local upper bound stays open.
    return dict(authority_effect="None", local_n6_lower_bound=3, local_n6_upper_bound=None,
                open_ai_lean_commit="1581d4cbdd69a0faf34b2089614fe2a814316a6a",
                open_ai_lean_toolchain="leanprover/lean4:v4.34.1", open_ai_lean_upper_bound=5,
                open_ai_lean_excludes_four=False, open_ai_binary64_seed_centers=249878,
                open_ai_binary64_compiler="Ubuntu GCC 13.3.0 -O3 -march=native -ffp-contract=off",
                open_ai_binary64_upper_bound=3, spectrum_ordering_exact=True)


def report():
    return dict(authority_effect="None", tao_bridges=tao_bridges(), constructive_triple=constructive(),
                tao_fourier=tao_fourier(), f6_obstruction=shared_columns(), entry_179=entry_179(),
                terms_envelope=terms(), accepted=True)
