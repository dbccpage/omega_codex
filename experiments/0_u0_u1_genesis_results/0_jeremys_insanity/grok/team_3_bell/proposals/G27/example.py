"""G27. A constant loss of 3/20 is not the Q2 correlator tuple."""
from fractions import Fraction

constant_loss = (Fraction(3, 20), Fraction(3, 20), Fraction(3, 20), Fraction(3, 20))
q2 = (Fraction(3, 5), Fraction(3, 5), Fraction(4, 5), Fraction(-4, 5))

assert constant_loss != q2
assert len(constant_loss) == len(q2)
