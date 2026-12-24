#!/usr/bin/env python3
"""Exact finite checks for the 2x2x2 Bell countermodel and local bound.

Uses only Python's standard library and fractions.Fraction.
"""
from fractions import Fraction
from itertools import product
from math import sqrt, cos, pi

BITS = (0, 1)
SIGNS = (-1, 1)


def pr_probability(a, b, x, y):
    """p(a,b|x,y) = 1/2 iff a XOR b = x*y; exact rational."""
    return Fraction(1, 2) if (a ^ b) == (x & y) else Fraction(0, 1)


def correlation_from_table(x, y):
    return sum((pr_probability(a, b, x, y) * ((-1) ** (a + b))
                for a, b in product(BITS, repeat=2)), Fraction(0))


def check_pr_box():
    correlations = {}
    for x, y in product(BITS, repeat=2):
        marg_a = [sum((pr_probability(a, b, x, y) for b in BITS), Fraction(0))
                  for a in BITS]
        marg_b = [sum((pr_probability(a, b, x, y) for a in BITS), Fraction(0))
                  for b in BITS]
        assert marg_a == [Fraction(1, 2), Fraction(1, 2)]
        assert marg_b == [Fraction(1, 2), Fraction(1, 2)]
        correlations[(x, y)] = correlation_from_table(x, y)
    chsh = (correlations[(0, 0)] + correlations[(0, 1)]
            + correlations[(1, 0)] - correlations[(1, 1)])
    assert correlations == {(0, 0): Fraction(1), (0, 1): Fraction(1),
                            (1, 0): Fraction(1), (1, 1): Fraction(-1)}
    assert chsh == 4
    return correlations, chsh


def check_local_deterministic_chsh():
    # Each strategy is determined by A0,A1,B0,B1 in {-1,+1}.
    values = []
    perfect_pr_strategies = 0
    for a0, a1, b0, b1 in product(SIGNS, repeat=4):
        e00, e01 = a0 * b0, a0 * b1
        e10, e11 = a1 * b0, a1 * b1
        s = e00 + e01 + e10 - e11
        values.append(s)
        # PR target: E00=E01=E10=+1 and E11=-1.
        if (e00, e01, e10, e11) == (1, 1, 1, -1):
            perfect_pr_strategies += 1
    assert len(values) == 16
    assert max(abs(s) for s in values) == 2
    assert perfect_pr_strategies == 0
    return max(abs(s) for s in values), len(values), perfect_pr_strategies


def quantum_fixed_settings(phi):
    # Singlet; A0=z, A1(phi)=cos(phi)x+sin(phi)y;
    # B0=(z+x)/sqrt(2), B1=(z-x)/sqrt(2).
    # Returned in the convention S=E00+E01+E10-E11.
    e00 = -1 / sqrt(2)
    e01 = -1 / sqrt(2)
    e10 = -cos(phi) / sqrt(2)
    e11 = cos(phi) / sqrt(2)
    s = e00 + e01 + e10 - e11
    return (e00, e01, e10, e11), s


def main():
    corr, spr = check_pr_box()
    local_bound, strategy_count, perfect_count = check_local_deterministic_chsh()
    # An exact phase point phi=pi/3 has S=-3/sqrt(2), while optimized QM stays 2sqrt(2).
    e, s = quantum_fixed_settings(pi / 3)
    assert abs(s + 3 / sqrt(2)) < 1e-12
    print('PASS PR exact context distributions: 4 contexts, 16 entries, normalized.')
    print('PASS PR local marginals: all uniform 1/2 and setting-independent.')
    print('PASS PR correlations:', corr, 'CHSH=', spr)
    print('PASS local deterministic strategies:', strategy_count,
          'max |CHSH|=', local_bound, 'perfect PR strategies=', perfect_count)
    print('PASS phase-linked quantum CHSH at phi=pi/3:', s,
          '(exact value -3/sqrt(2)); optimized bound remains 2sqrt(2) by local-unitary invariance.')
    print('No continuum or gravity dynamics are tested by this checker.')

if __name__ == '__main__':
    main()
