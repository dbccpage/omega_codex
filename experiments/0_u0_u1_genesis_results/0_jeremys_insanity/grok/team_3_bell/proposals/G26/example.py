"""G26. Section 19.11 sum is 14/5, and that tuple is not the Q2 tuple."""
from fractions import Fraction

section_1911 = (Fraction(4, 5), Fraction(4, 5), Fraction(4, 5), Fraction(-2, 5))
q2 = (Fraction(3, 5), Fraction(3, 5), Fraction(4, 5), Fraction(-4, 5))
signed = section_1911[0] + section_1911[1] + section_1911[2] - section_1911[3]

assert signed == Fraction(14, 5)
assert section_1911 != q2
