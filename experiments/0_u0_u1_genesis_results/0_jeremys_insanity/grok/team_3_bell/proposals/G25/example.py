from fractions import Fraction

q2 = (Fraction(3, 5), Fraction(3, 5), Fraction(4, 5), -Fraction(4, 5))
wigner = (Fraction(3, 5), Fraction(4, 5), Fraction(4, 5), -Fraction(3, 5))
wigner_sum = Fraction(3, 5) + Fraction(4, 5) + Fraction(4, 5) - (-Fraction(3, 5))
assert wigner_sum == Fraction(14, 5)
assert wigner_sum == wigner[0] + wigner[1] + wigner[2] - wigner[3]
assert 3 + 4 + 4 + 3 == 14
assert Fraction(3 + 4 + 4 + 3, 5) == wigner_sum
assert q2 != wigner
