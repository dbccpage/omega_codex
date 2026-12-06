from fractions import Fraction


def chsh(a, b, c, d):
    return a + b + c - d


assert chsh(Fraction(1), Fraction(1), Fraction(1), Fraction(-1)) == Fraction(4)
