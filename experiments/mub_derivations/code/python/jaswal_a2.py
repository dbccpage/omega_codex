# SPDX-License-Identifier: Apache-2.0
"""Jaswal Appendix A.2, exception 3, using phases and exact cyclotomic sums."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product

from finite_bridge import DIM, flat_orthogonal, root_sum, two_circulant


def fourier(x=0, y=0):
    return [[(12*(r//3)*(c//3)-8*(r%3)*(c%3)+(0, x, y)[r%3]*(c//3)) % 24
             for c in DIM] for r in DIM]


def third(slope0, slope1):
    return [[(6*(r//3)*(1+2*(c//3)) + 8*((slope0, slope1)[c//3]*(r%3)**2+(r%3)*(c%3))) % 24
             for c in DIM] for r in DIM]


def adjoint(matrix):
    return [[-a % 24 for a in col] for col in zip(*matrix)]


def transition(left, right):
    # sqrt(6) = (z^3 + z^-3)(z^2 + z^-2), z = exp(2 pi i/24).
    multiples = {tuple(root_sum(t+k for k in (5, 1, -1, -5))): t for t in range(24)}
    if not (flat_orthogonal(left) and flat_orthogonal(right)):
        raise ValueError("non-Hadamard triplet input")
    grid = []
    for u in zip(*left):
        row = []
        for v in zip(*right):
            value = tuple(root_sum(b-a for a, b in zip(u, v)))
            if value not in multiples:
                raise ValueError("normalized transition entry is outside the 24th roots")
            row.append(multiples[value])
        grid.append(row)
    if not flat_orthogonal(grid):
        raise ValueError("non-Hadamard transition")
    return grid


def row_key(rows):
    return tuple(sorted(tuple(row) for row in rows))


@lru_cache(maxsize=1)
def templates():
    result = defaultdict(set)
    for x, y in product(range(24), repeat=2):
        result[row_key(fourier(x, y))].add((x, y))
    return result


def matches(matrix):
    # Once the pivot row and ordered columns are chosen, row order is free.
    # The two parameters occur as entries in the dephased matrix, hence lie in mu_24.
    found = set()
    for r, c in product(DIM, repeat=2):
        dep = [[(x+matrix[r][c]-row[c]-matrix[r][j]) % 24 for j, x in enumerate(row)] for row in matrix]
        for rest in permutations(k for k in DIM if k != c):
            columns = (c, *rest)
            key = row_key(tuple(row[j] for j in columns) for row in dep)
            found.update(templates().get(key, ()))
    return found


def classify(matrix):
    ft, f = matches(matrix), matches(tuple(zip(*matrix)))
    expected = {(x, y) for x, y in product(range(0, 24, 4), repeat=2) if (x+y) % 12 != 0}
    h = {(matrix[i][j]+matrix[k][l]-matrix[i][l]-matrix[k][j]) % 24 for i, j, k, l in product(DIM, repeat=4)}
    return dict(ft_match_count=len(ft), f_match_count=len(f), matches_f6=(0, 0) in ft | f,
                matches_expected_24_mu6_ft=ft == expected, matches_expected_24_mu6_f=f == expected,
                haagerup_set_size=len(h), haagerup_subset_mu6=all(e % 4 == 0 for e in h))


def monomial(m, target, rows, cols, left, right):
    return (sorted(rows) == list(DIM) and sorted(cols) == list(DIM)
            and all((left[i]+m[rows[i]][cols[j]]+right[j]-target[i][j]) % 24 == 0 for i, j in product(DIM, repeat=2)))


def dephased(m, target, rows, cols):
    return monomial(m, target, rows, cols, [-m[r][cols[0]] for r in rows],
                    [m[rows[0]][cols[0]]-m[rows[0]][c] for c in cols])


def multiply(p, q):
    coefficients = [0]*15
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            coefficients[i+j] += a*b
    for k in range(14, 7, -1):
        coefficients[k-4] += coefficients[k]
        coefficients[k-8] -= coefficients[k]
    return coefficients[:8]


@lru_cache(maxsize=24)
def cube_power_holds(phase):
    # Each unnormalized cube entry has a factor sqrt(6). Raise its field
    # representation to the 24th power before comparing the integer 6^12.
    z = root_sum(phase+k for k in (5, 1, -1, -5))
    square = multiply(z, z)
    fourth = multiply(square, square)
    eighth = multiply(fourth, fourth)
    return multiply(multiply(eighth, eighth), eighth) == [6**12]+[0]*7


def cube_count(cyclic):
    first, second, last = cyclic
    return sum(cube_power_holds((first[i][j]+second[j][k]+last[k][i]) % 24) for i, j, k in product(DIM, repeat=3))


def report():
    f6, k1, k2 = fourier(), third(1, 1), third(1, 2)
    sz, companion = two_circulant((0, 16, 16), (0, 8, 8)), third(0, 0)
    transition(sz, companion)
    t1, a1 = transition(f6, k1), adjoint(k1)
    t2, a2 = transition(f6, k2), adjoint(k2)
    reports = [classify(m) for m in (f6, t2, a2)]
    n2 = sum(r["matches_f6"] for r in reports)
    if not (n2 == 1 and reports[0]["ft_match_count"] == reports[0]["f_match_count"] == 12
            and reports[1]["matches_expected_24_mu6_ft"] and reports[1]["f_match_count"] == 0
            and reports[2]["matches_expected_24_mu6_f"] and reports[2]["ft_match_count"] == 0
            and all(r["haagerup_subset_mu6"] and r["haagerup_set_size"] == 6 for r in reports)):
        raise ValueError("transition census differs")
    n1 = (int(reports[0]["matches_f6"])
          + monomial(t1, f6, [0, 2, 1, 3, 5, 4], DIM, [0, 8, 8, 6, 14, 14], [15, 23, 23, 21, 5, 5])
          + monomial(a1, f6, DIM, DIM, [0]*6, [0, 8, 8, 6, 14, 14]))
    rp = [0, 4, 2, 3, 1, 5]
    ft_ok = dephased(t2, fourier(4, 0), rp, [3, 4, 5, 1, 0, 2])
    f_ok = dephased(tuple(zip(*a2)), fourier(4, 0), rp, [3, 4, 5, 2, 0, 1])
    s12, s20 = two_circulant((0, 8, 0), (0, 16, 0)), two_circulant((0, 0, 8), (0, 16, 16))
    tc12 = flat_orthogonal(s12) and monomial(t2, s12, [0, 2, 1, 5, 4, 3], [0, 1, 2, 4, 5, 3],
                                             [0, 8, 16, 14, 22, 6], [15, 7, 23, 1, 17, 9])
    tc20 = flat_orthogonal(s20) and monomial(a2, s20, [0, 1, 2, 4, 3, 5], [0, 1, 2, 5, 3, 4],
                                             [0, 8, 0, 0, 8, 8], [0, 8, 16, 14, 22, 6])
    bottom = [0]*3+[18]*3
    u1 = monomial(companion, f6, DIM, [0, 2, 1, 3, 5, 4], bottom, [0]*6)
    target = [[k2[i][j] for j in (3, 5, 4, 0, 1, 2)] for i in DIM]
    u2 = monomial(sz, target, DIM, DIM, bottom, [0, -16, -16, 0, -8, -8])
    cubes = [cube_count((f6, t, a)) for t, a in ((t1, a1), (t2, a2))]
    if n1 != 3 or not all((ft_ok, f_ok, tc12, tc20, u1, u2)) or cubes != [216, 216]:
        raise ValueError("Jaswal equivalence or cube witness failed")
    return dict(authority_effect="None", accepted=True, mw2_triplet_valid=True, mw1_triplet_valid=True,
                szollosi_alpha0_triplet_valid=True, mw2_m01=reports[0], mw2_m12=reports[1], mw2_m20=reports[2],
                mw1_f6_transition_count=n1, mw2_f6_transition_count=n2, mw2_m12_matches_ft_e_ipi3_1=ft_ok,
                mw2_m20_matches_f_e_ipi3_1=f_ok, mw2_m12_two_circulant_13_14_verified=tc12,
                mw2_m20_two_circulant_13_14_verified=tc20, mw2_has_property_p=all((ft_ok, f_ok, tc12, tc20)),
                mw2_unitarily_equivalent_to_szollosi_alpha0=u1 and u2, mw2_antiunitarily_inequivalent_to_mw1=n1 != n2,
                mw1_cube_24th_roots_count=cubes[0], mw2_cube_24th_roots_count=cubes[1])
