"""G28. Equal sums do not identify the three correlator tuples.

The comparisons `14*14 < 8*25` and `14 > 2*5` are different statements.
They are not these four-component comparisons.
"""
from fractions import Fraction

q2 = (Fraction(3, 5), Fraction(3, 5), Fraction(4, 5), Fraction(-4, 5))
section_1911 = (Fraction(4, 5), Fraction(4, 5), Fraction(4, 5), Fraction(-2, 5))
wigner = (Fraction(3, 5), Fraction(4, 5), Fraction(4, 5), Fraction(-3, 5))


def signed_sum(row):
    return row[0] + row[1] + row[2] - row[3]


assert signed_sum(q2) == signed_sum(section_1911) == signed_sum(wigner) == Fraction(14, 5)
assert q2 != section_1911
assert q2 != wigner
assert section_1911 != wigner
