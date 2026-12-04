"""Certify every exact LDL^T pivot by outward interval arithmetic on Python integers."""
import math


def field_numerators(x, roots, unit):
    center = x[0] * unit + sum(a * r for a, r in zip(x[1:], roots))
    return center + sum(min(a, 0) for a in x[1:]), center + sum(max(a, 0) for a in x[1:])


def floor_log2(a, b):
    e = a.bit_length() - b.bit_length()
    if (a << max(-e, 0)) < (b << max(e, 0)):
        e -= 1
    return e


def initial_box(den, upper, bits, radbits):
    unit = 1 << radbits
    roots = [math.isqrt(d << (2 * radbits)) for d in (2, 3, 6)]
    absolute_den = den * unit
    scales = []
    for j, col in enumerate(upper):
        a, _ = field_numerators(col[j], roots, unit)
        if a <= 0:
            raise ArithmeticError("input diagonal lower bound not positive")
        scales.append(floor_log2(a, absolute_den) // 2)
    lo, hi = [], []
    for j, col in enumerate(upper):
        lo_row, hi_row = [], []
        for i, x in enumerate(col):
            a, b = field_numerators(x, roots, unit)
            e = bits - scales[j] - scales[i]
            bottom = absolute_den << max(-e, 0)
            lo_row.append((a << max(e, 0)) // bottom)
            hi_row.append(-((-b << max(e, 0)) // bottom))
        lo.append(lo_row)
        hi.append(hi_row)
    return lo, hi, scales


def interval_ldlt(lo, hi):
    # Mutate the lower triangles. All endpoints have the common divisor 2^bits.
    # In a rank-one update, (x/B)*(y/B)/(d/B)=(xy/d)/B.
    pivots = []
    for k in range(len(lo)):
        dl, dh = lo[k][k], hi[k][k]
        if dl <= 0 or dl > dh:
            raise ArithmeticError(f"unresolved pivot {k}")
        pivots.append([dl, dh])
        for i in range(k+1, len(lo)):
            lo_i, hi_i = lo[i], hi[i]
            a, b = lo_i[k], hi_i[k]
            if a == b == 0:
                continue
            for j in range(k+1, i+1):
                c, d = lo[j][k], hi[j][k]
                if c == d == 0:
                    continue
                products = a*c, a*d, b*c, b*d
                mn, mx = min(products), max(products)
                lowquot = mn // (dl if mn < 0 else dh)
                highquot = -((-mx) // (dh if mx < 0 else dl))
                lo_i[j] -= highquot
                hi_i[j] -= lowquot
    return pivots


def positive_pivots(den, s, bits=32, radbits=128):
    lo, hi, scales = initial_box(den, s, bits, radbits)
    # The terms below count both symmetric offdiagonal entries of E=A-diag(A).
    min_diag = min(r[-1] for r in lo)
    off = [max(abs(lo[i][j]),abs(hi[i][j])) for i in range(len(lo)) for j in range(i)]
    sumsq = 2 * sum(t*t for t in off)
    if min_diag <= 0 or min_diag**2 <= sumsq:
        raise ArithmeticError("Frobenius positivity comparison failed")
    pivots = interval_ldlt(lo, hi)
    return {"radical_bits":radbits, "fixed_point_bits":bits, "diagonal_scale_exponents":scales,
            "pivot_numerator_intervals":pivots, "smallest_pivot_lower_numerator":min(x[0] for x in pivots),
            "largest_pivot_upper_numerator":max(x[1] for x in pivots),
            "widest_pivot_interval_numerator":max(b-a for a,b in pivots),
            "initial_min_diagonal_lower_numerator":min_diag, "max_off_diagonal_abs_numerator":max(off),
            "frobenius_off_upper_squared_numerator":sumsq, "floor_comparison_left_squared_numerator":min_diag**2}
