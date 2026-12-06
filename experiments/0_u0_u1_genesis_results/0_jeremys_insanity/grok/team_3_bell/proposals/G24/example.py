from fractions import Fraction

q2 = Fraction(3, 5) + Fraction(3, 5) + Fraction(4, 5) - (-Fraction(4, 5))
assert q2 == Fraction(14, 5)
assert 3 + 3 + 4 + 4 == 14
assert Fraction(3 + 3 + 4 + 4, 5) == q2
