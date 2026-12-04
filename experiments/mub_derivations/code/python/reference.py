"""Independent exact reference calculations for the MUB command line."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
import re
import sys

import center_locus
import circle_cover
import classification_records
import exceptional
import finite_bridge
import jaswal_a2
import isolated_locus
import isolated_wall
import family_bounds
import product_ceilings
import quaternionic_obstructions
import quadrant
import published_ratios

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


def circulant_polynomial(charge, transpose):
    coefficients = Counter()
    for col in range(6):
        sign, powers = 1, [0] * 6
        for row, weight in enumerate(charge):
            i, j = (col, row) if transpose else (row, col)
            symbol, exponent, factor = circulant_entry(i, j)
            powers[symbol] += exponent * weight
            if weight % 2:
                sign *= factor
        coefficients[tuple(powers)] += sign
    return {k: v for k, v in coefficients.items() if v}


def fourier_polynomial(charge, transpose):
    """Group columns by their powers of x and y, summing coefficients in Z[zeta6]."""
    phases = {}
    for col in range(6):
        x = y = phase = 0
        for row, weight in enumerate(charge):
            i, j = (row, col) if transpose else (col, row)
            a, b = divmod(i, 3)
            c, k = divmod(j, 3)
            phase += (3 * a * c - 2 * b * k) * weight
            x += (b == 1) * c * weight
            y += (b == 2) * c * weight
        phases.setdefault((x, y), []).append(phase)
    return {key: total for key, values in phases.items() if (total := root_sum(values)) != (0, 0)}


def evaluate_at_twelfth_root(poly, x_power):
    """Evaluate at x=zeta12^x_power and y=1, reducing modulo Phi_12."""
    coefficients = [0] * 12
    for (x, _), (a, b) in poly.items():
        coefficients[(x * x_power) % 12] += a
        coefficients[(x * x_power + 2) % 12] += b
    for k in range(11, 3, -1):
        coefficients[k-2] += coefficients[k]
        coefficients[k-4] -= coefficients[k]
    return coefficients[:4]


def two_circulant():
    scales = [-3, -1, 1, 3, 5, 7]
    verified = circulants = direct = vanishing = 0
    sixth_root = True
    for m in scales:
        residuals = Counter()
        for plus in combinations(range(6), 3):
            charge = [m if j in plus else -m for j in range(6)]
            for transpose in (True, False):
                if circulant_polynomial(charge, transpose):
                    raise ValueError("nonzero circulant Laurent coefficient")
                circulants += 1
                verified += m in (1, 3)
            if fourier_polynomial(charge, False):
                raise ValueError("nonzero Fourier Laurent coefficient")
            direct += 1
            poly = fourier_polynomial(charge, True)
            if m % 3:
                if poly:
                    raise ValueError("nonzero transposed Fourier coefficient")
                vanishing += 1
            else:
                residuals[tuple(sorted(poly.items()))] += 1
                if m == 3 and any(evaluate_at_twelfth_root(poly, 2)):
                    sixth_root = False
        if m % 3 == 0:
            delta = 2 * m
            exponents = [(delta, 0), (-delta, 0), (0, delta), (0, -delta),
                         (delta, -delta), (-delta, delta)]
            expected = {tuple(sorted([((0, 0), (3, 0)), (e, (-3, 0))])): 2 for e in exponents}
            zero = residuals.pop((), 0)
            if zero != 8 or residuals != expected:
                raise ValueError("wrong Fourier residual partition")
            nonzero = sum(residuals.values())
    even = sum(circulant_polynomial([2, 2, 2, -2, -2, -2], False).values())
    remark = fourier_polynomial([-3, 3, -3, -3, 3, 3], True)
    countermodel = evaluate_at_twelfth_root(remark, 1) == [6, 0, 0, 0]
    if even != 6 or not countermodel or not sixth_root:
        raise ValueError("odd-dilation controls failed")
    prop = dict(authority_effect="None", tested_odd_multipliers=scales,
                two_circulant_identities_checked=circulants, fourier_f_identities_checked=direct,
                fourier_ft_vanishing_checked=vanishing, fourier_ft_div3_zero_words_per_m=zero,
                fourier_ft_div3_residual_words_per_m=nonzero, clocked_triplet_product_vanishes_all_odd=True,
                even_m_two_circulant_all_one_value=even, remark_913_countermodel_m3_value_is_six=countermodel,
                sixth_root_m3_all_vanish=sixth_root, accepted=True)
    return dict(authority_effect="None", identities=verified,
                status="all_laurent_coefficients_cancel", prop_9_12=prop)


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
    return dict(authority_effect="None", accepted=orthonormal and total == 45, total=str(total),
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
    return dict(authority_effect="None", floor_lower_bound=str(lower), reported_radius=str(r),
                calibration_error=str(e), gap=str(gap),
                status="excluded_on_supplied_floor" if gap > 0 else "inconclusive")


def report(arguments):
    if arguments[:1] == ["circle-cover-bounds"] and len(arguments) == 2:
        return circle_cover.replay(arguments[1])
    if arguments[:1] == ["classification-records"] and len(arguments) <= 2:
        return classification_records.report(*arguments[1:])
    if arguments[:1] == ["quaternionic-obstructions"]:
        return quaternionic_obstructions.report(arguments[1:])
    if arguments[:1] == ["isolated-wall"]:
        return isolated_wall.report(arguments[1:])
    if arguments[:1] == ["isolated-locus"]:
        return isolated_locus.report(arguments[1:])
    if arguments == ["jaswal-appendix-a2"]:
        return jaswal_a2.report()
    if arguments == ["openai-bridge"]:
        return finite_bridge.report()
    if arguments[:1] == ["published-ratios"]:
        return published_ratios.report(arguments[1:])
    if arguments[:1] == ["family-archive-sample"] and len(arguments) <= 2:
        return family_bounds.sample(*arguments[1:])
    if arguments[:2] == ["family-bounds", "--mode"] and len(arguments) in (3, 4):
        modes = {"boundary": family_bounds.boundary, "maximum": family_bounds.maximum, "minimum": family_bounds.minimum}
        if arguments[2] in modes:
            return modes[arguments[2]](*arguments[3:])
    if arguments and arguments[0] == "tao-cross-ratios" and len(arguments) in (1, 2):
        return exceptional.cross_ratios(*arguments[1:])
    if arguments == ["balanced-words"]:
        return {name: sorted([weight if i in plus else -weight for i in range(6)]
                             for plus in combinations(range(6), 3))
                for name, weight in (("gamma1", 1), ("gamma2", 3))}
    jobs = {"center-locus": center_locus.report, "quadrant": quadrant.report, "product-ceilings": product_ceilings.report, "exceptional-corners": exceptional.corners, "cube-fibers": cube_fibers, "frame-potential": frame_potential,
            "quaternionic-quartet": quartet, "two-circulant": two_circulant}
    if len(arguments) == 1 and arguments[0] in jobs:
        return jobs[arguments[0]]()
    if len(arguments) == 4 and arguments[0] == "agreement-margin":
        if not all(re.fullmatch(r"[+-]?\d+(?:/[+-]?\d+)?", arg) for arg in arguments[1:]):
            raise ValueError("use an integer or n/d for each rational")
        return margin(*arguments[1:])
    raise ValueError(f"unsupported command or arguments: {arguments}")


if __name__ == "__main__":
    try:
        print(json.dumps(report(sys.argv[1:]), indent=2))
    except (ValueError, ZeroDivisionError) as error:
        sys.exit(str(error))
