"""Independent exact reference calculations for five MUB commands."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
import re
import sys

# Coordinates in the integral basis (1, exp(i*pi/3)).
ROOTS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def root_sum(exponents):
    x = y = 0
    for exponent in exponents:
        a, b = ROOTS[exponent % 6]
        x += a
        y += b
    return x, y


def cube_fibers():
    count = 0
    survivors = []
    for row in combinations_with_replacement(range(6), 6):
        count += 1
        if root_sum(row) == root_sum(2 * k for k in row) == (0, 0):
            for parity in (0, 1):
                if root_sum(k for k in row if k % 2 == parity) != (0, 0):
                    raise ValueError("nonzero fiber")
            survivors.append([row.count(k) for k in range(6)])
    return dict(histograms_checked=count, zero_moment_histograms=sorted(survivors))


def circulant_entry(row, col):
    """Return the phase symbol, conjugation exponent and real sign."""
    top, left = row < 3, col < 3
    phase = (col - row if top else row - col) % 3
    return phase + 3 * (top != left), 1 if top else -1, 1 if top or left else -1


def two_circulant():
    verified = 0
    for plus in combinations(range(6), 3):
        for scale in (1, 3):
            for transpose in (False, True):
                coefficients = Counter()
                for col in range(6):
                    sign, powers = 1, [0] * 6
                    for row in range(6):
                        charge = scale if row in plus else -scale
                        i, j = (col, row) if transpose else (row, col)
                        symbol, exponent, factor = circulant_entry(i, j)
                        powers[symbol] += exponent * charge
                        if charge % 2:
                            sign *= factor
                    coefficients[tuple(powers)] += sign
                if any(coefficients.values()):
                    raise ValueError("nonzero Laurent coefficient")
                verified += 1
    return dict(identities=verified, status="all_laurent_coefficients_cancel")


def frame_potential():
    tao = ("000000", "001122", "010221", "012012", "022101", "021210")
    bases = [
        [[r * j for r in range(6)] for j in range(6)],
        [[r * j + 2 * r * r for r in range(6)] for j in range(6)],
        [[2 * int(tao[r][j]) for r in range(6)] for j in range(6)],
    ]
    # Identity against itself contributes 6. Its ordered cross terms
    # with the three flat bases contribute 2 * 3 * 36 * (1/6)^2.
    total = Fraction(12)
    orthonormal = True
    for i, left in enumerate(bases):
        for j, right in enumerate(bases):
            for k, v in enumerate(left):
                for m, w in enumerate(right):
                    a, b = root_sum(y - x for x, y in zip(v, w))
                    prob = Fraction(a*a + a*b + b*b, 36)
                    total += prob**2
                    if i == j and prob != int(k == m):
                        orthonormal = False
    ideal, welch = 4 * (6 + 4 - 1), Fraction(2 * 24**2, 6 * 7)
    return dict(accepted=orthonormal and total == 45, total=str(total),
                ideal=str(ideal), defect=str(total - ideal), welch_bound=str(welch),
                welch_bound_satisfied=total >= welch, bases_orthonormal=orthonormal,
                nonexistence_established=False)


def quartet():
    # Each nonzero coordinate is n * zeta12**k * j**p with p zero or one.
    # The involution on complex scalars is j*z = conjugate(z)*j.
    def entry(basis, column, row):
        if basis == 0:
            return int(row == column), 0, 0
        r, odd = divmod(row, 2)
        c, sign = divmod(column, 2)
        k = 4 * ((basis - 1) * r*r + r*c) + 3 * (odd and basis == 2)
        return (-2 if odd and sign else 2), k % 12, int(odd and basis == 3)

    def reduced(coefficients):
        # Phi_12(x) = x^4 - x^2 + 1. Reduce in descending order.
        v = list(coefficients)
        for k in range(11, 3, -1):
            v[k - 2] += v[k]
            v[k - 4] -= v[k]
        return v[:4]

    def gram(b, c, d, e):
        parts = [[0] * 12 for _ in range(2)]
        for row in range(6):
            n, x, p = entry(b, c, row)
            m, y, q = entry(d, e, row)
            # Quaternion conjugation sends z to conj(z) and z*j to -z*j.
            if p:
                sign, angle = (-1 if q == 0 else 1), x - y
            else:
                sign, angle = 1, y - x
            parts[p ^ q][angle % 12] += sign * m * n
        return parts

    lengths = [1, 24, 24, 24]
    within = between = 0
    for b in range(4):
        for d in range(b, 4):
            for c in range(6):
                for e in range(6):
                    parts = gram(b, c, d, e)
                    if b == d:
                        diagonal = lengths[b] if c == e else 0
                        if [reduced(v) for v in parts] != [[diagonal, 0, 0, 0], [0]*4]:
                            raise ValueError(f"within-basis Gram mismatch at {b,c,e}")
                        within += 1
                    else:
                        norm = [0] * 12
                        for part in parts:
                            for k, x in enumerate(part):
                                for j, y in enumerate(part):
                                    norm[(k-j) % 12] += 6*x*y
                        if reduced(norm) != [lengths[b]*lengths[d], 0, 0, 0]:
                            raise ValueError(f"cross-basis norm mismatch at {b,c,d,e}")
                        between += 1
    return dict(squared_lengths=lengths, within_basis_entries=within,
                between_basis_entries=between)


def margin(floor, radius, calibration):
    def rational(value):
        numerator, sep, denominator = value.partition("/")
        return Fraction(int(numerator), int(denominator) if sep else 1)

    lower, r, e = map(rational, (floor, radius, calibration))
    if not 0 <= lower <= 1 or r < 0 or e < 0:
        raise ValueError("floor must be in [0,1] and both tolerances nonnegative")
    gap = lower - Fraction(1, 6) - 6 * (r + e)**2
    return dict(floor_lower_bound=str(lower), reported_radius=str(r),
                calibration_error=str(e), gap=str(gap),
                status="excluded_on_supplied_floor" if gap > 0 else "inconclusive")


def report(arguments):
    jobs = {"cube-fibers": cube_fibers, "frame-potential": frame_potential,
            "quaternionic-quartet": quartet, "two-circulant": two_circulant}
    if len(arguments) == 1 and arguments[0] in jobs:
        return jobs[arguments[0]]()
    if len(arguments) == 4 and arguments[0] == "agreement-margin":
        if not all(re.fullmatch(r"[+-]?\d+(?:/[+-]?\d+)?", arg) for arg in arguments[1:]):
            raise ValueError("use an integer or n/d for each rational")
        return margin(*arguments[1:])
    raise ValueError("expected cube-fibers, frame-potential, quaternionic-quartet, "
                     "two-circulant, or agreement-margin FLOOR RADIUS CALIBRATION")


if __name__ == "__main__":
    try:
        print(json.dumps(report(sys.argv[1:]), indent=2))
    except (ValueError, ZeroDivisionError) as error:
        sys.exit(str(error))
