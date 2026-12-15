# SPDX-License-Identifier: Apache-2.0
"""Exact contraction test for the two three-row Gram systems at a seed center."""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations

SCALE = 1 << 90
EPS = Fraction(1, 1 << 72)
RADIUS = Fraction(1, 1 << 32)


@lru_cache(maxsize=4096)
def cis(t):
    """Approximate exp(i t) on the 2^-90 grid, with componentwise error < EPS."""
    if abs(t) > 8:
        raise ValueError("angle outside the certified Taylor range")
    a, b = SCALE, 0
    for k in range(80, 0, -1):
        den = k * t.denominator
        a, b = SCALE + (-t.numerator * b) // den, (t.numerator * a) // den
    return Fraction(a, SCALE), Fraction(b, SCALE)


def inverse(matrix):
    n = len(matrix)
    rows = [row + [Fraction(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [x/scale for x in rows[j]]
        for i in range(n):
            if i != j:
                weight = rows[i][j]
                rows[i] = [x-weight*y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def side_contracts(theta, side):
    a, b, c, d = theta
    first = [0, a, b, *side[:3]]
    second = [0, c, d, *side[3:]]
    args = [first, second, [x-y for x, y in zip(first, second)]]
    jac = [[Fraction(0) for _ in range(6)] for _ in range(6)]
    residual = Fraction(0)
    for pair, phases in enumerate(args):
        values = [cis(Fraction(t)) for t in phases]
        residual = max(residual, *(abs(sum(coords)) for coords in zip(*values)))
        # Each variable occurs once in a row and once in the mutual inner product.
        for col, (re, im) in enumerate(values[3:]):
            for block, coeff in enumerate(((1, 0), (0, 1), (1, -1))[pair]):
                jac[2*pair][3*block+col] = -coeff*im
                jac[2*pair+1][3*block+col] = coeff*re
    inv = inverse(jac)
    if inv is None:
        return False
    norm = max(sum(map(abs, row)) for row in inv)
    slope = 6*norm*(2*RADIUS + EPS)
    return norm*(residual + 6*EPS) + slope*RADIUS < RADIUS


def orientation(side, sign):
    # The imaginary part of perm(S)*det(S)^2*conj(product of entries of S).
    # The first row of S consists of ones.
    def mul(z, w):
        a, b = z
        c, d = w
        return a*c-b*d, a*d+b*c

    entries = [cis(x) for x in side]
    terms = [(p, mul(entries[p[1]], entries[3+p[2]])) for p in permutations(range(3))]
    det = [0, 0]
    perm = [0, 0]
    for p, term in terms:
        inversions = sum(i > j for k, i in enumerate(p) for j in p[k+1:])
        for k in range(2):
            perm[k] += term[k]
            det[k] += (-1)**inversions * term[k]
    prod = (1, 0)
    for a, b in entries:
        prod = mul(prod, (a, -b))
    imag = mul(mul(perm, mul(det, det)), prod)[1]
    error = 216 * 24 * (RADIUS + 2*EPS)
    return sign * imag > error


def verify(theta, phases, sign):
    def dephased(i, j):
        return phases[6*i+j] - phases[6*i] - phases[j] + phases[0]

    row = [dephased(i, j) for i in (1, 2) for j in (3, 4, 5)]
    col = [dephased(j, i) for i in (1, 2) for j in (3, 4, 5)]
    return (sign in (-1, 1) and side_contracts(theta, row) and orientation(row, sign)
            and side_contracts([theta[i] for i in (0, 2, 1, 3)], col) and orientation(col, -sign))


def center_completion(theta, phases):
    """Check all nine proposed entries against the unitary block completion."""
    h = [[phases[6*i+j] - phases[6*i] - phases[j] + phases[0] for j in range(6)]
         for i in range(6)]
    for (i, j), t in zip(((1, 1), (1, 2), (2, 1), (2, 2)), theta):
        h[i][j] = t
    sampled = [[cis(Fraction(t)) for t in row] for row in h]
    # The first row of B consists of ones. Expand det B along this row.
    real = imag = 0
    for _, j, k in permutations(range(3)):
        a, b = sampled[1][3+j]
        x, y = sampled[2][3+k]
        sign = 1 if k == (j+1) % 3 else -1
        real += sign*(a*x-b*y)
        imag += sign*(a*y+b*x)
    error = RADIUS + 2*EPS
    det_lower = max(abs(real), abs(imag)) - 18*error
    if det_lower <= 0:
        return False
    for lower_row in sampled[3:]:
        for upper_row in sampled[:3]:
            re = im = 0
            for (a, b), (x, y) in zip(lower_row, upper_row):
                re += a*x+b*y
                im += b*x-a*y
            bound = abs(re) + abs(im) + 18*error
            if 6*bound >= det_lower * Fraction(1, 1 << 22):
                return False
    return True
