"""Order-six Hadamard corner invariants and oriented 2×2 cross ratios."""
from collections import Counter
from itertools import combinations, product
import json


def phases(rows, scale=1):
    return [[scale * int(entry) for entry in row] for row in rows]


# Coordinates of the real traces 2 Re(zeta_6**k).
TRACE6 = (2, 1, -1, -2, -1, 1)
FOURIER = [[row * col for col in range(6)] for row in range(6)]
TAO_CORNER = phases(("000000", "001221", "010122", "021012", "022101", "012210"), 2)
TRANSITION = phases(("000000", "042153", "024024", "000333", "042420", "024351"))
TAO_CHART = phases(("000000", "001122", "010221", "012012", "022101", "021210"), 8)


def squared_norm(exponents):
    # The diagonal terms of |sum z_i|² are 1 and each pair contributes 2 Re(z_i/z_j).
    return len(exponents) + sum(TRACE6[(i - j) % 6] for i, j in combinations(exponents, 2))


def hadamard(table):
    return all(squared_norm([a - b for a, b in zip(row, other)]) == 0
               for row, other in combinations(table, 2))


def invariant(table, rows, cols):
    # For the three negative row-difference sums s,u,v compute 2 Re(s v conj(u))
    # directly as 27 traces of roots of unity. The three leading signs contribute -1.
    s, u, v = [[table[j][k] - table[i][k] for k in cols] for i, j in combinations(rows, 2)]
    x, y, z = map(squared_norm, (s, u, v))
    j = -sum(TRACE6[(a + b - c) % 6] for a, b, c in product(s, v, u))
    p = x + y + z
    g, eta = 27 - 3*p + j, 9 - p + j
    chi = x*y + x*z + y*z - x*y*z - (p-9)*(p-18) + (p-15)*j
    return 4*g*g*eta - chi*chi


def corners():
    triples = list(combinations(range(6), 3))
    tables = FOURIER, TAO_CORNER, TRANSITION
    if not all(map(hadamard, tables)):
        raise ValueError("non-Hadamard corner input")
    spectra = [Counter(str(invariant(table, rs, cs)) for rs, cs in product(triples, repeat=2))
               for table in tables]
    if spectra != [{"0": 400}, {"0": 40, "243": 360}, {"0": 256, "27": 108, "243": 36}]:
        raise ValueError("corner census mismatch")
    bad = [row.copy() for row in FOURIER]
    bad[1][1] += 1
    negative = invariant(bad, (0, 1, 2), (1, 3, 4))
    positive = invariant(TAO_CORNER, (0, 1, 2), (0, 1, 2))
    zero = invariant(TAO_CORNER, (0, 1, 2), (0, 3, 5))
    if hadamard(bad) or (negative, positive, zero) != (-1701, 243, 0):
        raise ValueError("corner controls failed")
    return dict(accepted=True, authority_effect="None", total_corners_checked=2*len(triples)**2,
                f6_is_hadamard=True, tao_is_hadamard=True, ft_zeta6_one_is_hadamard=True,
                f6_r_census=spectra[0], tao_r_census=spectra[1], ft_zeta6_one_r_census=spectra[2],
                f6_separated_from_tao=spectra[0] != spectra[1],
                ft_zeta6_one_separated_from_f6_and_tao=spectra[2] not in spectra[:2],
                perturbed_f6_negative_corner_r=negative, tao_positive_corner_witness_r=positive,
                tao_zero_corner_countermodel_r=zero)


def cross_ratios(encoded=None):
    table = TAO_CHART if encoded is None else json.loads(encoded)
    if (type(table) is not list or len(table) != 6 or
            any(type(row) is not list or len(row) != 6 for row in table) or
            any(type(x) is not int or not -(2**63) <= x < 2**63 for row in table for x in row)):
        raise ValueError("expected six rows of six signed 64-bit exponents")
    # Fix the first row and column at 1 by diagonal rephasing.
    normalized = [[(v - row[0] - table[0][c] + table[0][0]) % 24 for c, v in enumerate(row)]
                  for row in table]
    if normalized != TAO_CHART:
        raise ValueError("unexpected Tao phase representative")
    values = [(table[i][a] - table[i][b] - table[j][a] + table[j][b]) % 24
              for (i, j), (a, b) in product(combinations(range(6), 2), repeat=2)]
    histogram = Counter(map(str, values))
    if histogram != {"0": 45, "8": 93, "16": 87}:
        raise ValueError("cross-ratio census mismatch")
    return dict(authority_effect="None", exponents_mod24=values, histogram=histogram, accepted=True)
