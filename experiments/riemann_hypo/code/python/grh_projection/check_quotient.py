"""Exact checks for the two rational Gram examples in the accompanying note."""
from fractions import Fraction


def order_at_five(n):
    if n <= 0:
        raise ValueError("expected a positive integer")
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v


def log_norm_exponent(q):
    """Return log_5 |q|_5 for a positive rational."""
    return order_at_five(q.denominator) - order_at_five(q.numerator)


def check_gram(t, visible, ref_gram):
    """Apply ((t,-1),(1,0)), whose full Gram determinant is one."""
    a, b = visible
    twisted_gram = (t*a-b)**2 + a*a
    assert (t*t+1)*1 - (-t)**2 == 1
    visible_ratio = Fraction(twisted_gram, ref_gram)
    quotient_ratio = 1 / visible_ratio
    assert visible_ratio * quotient_ratio == 1
    assert log_norm_exponent(visible_ratio) + log_norm_exponent(quotient_ratio) == 0
    return log_norm_exponent(quotient_ratio)


def main():
    # The recurrence used in Lean with visible e1 and a changing lift.
    t = 2
    for j in range(12):
        assert check_gram(t, (1, 0), 1) >= j+1
        t += t*t+1

    # A fixed lift suffices if the visible direction is allowed to vary.
    # For T=((1,-1),(1,0)) take y=(1,1-h). Then T y=(h,1).
    # h=2 mod 5 would make h-1 a unit and 1+(h-1)^2 a unit at 5.
    h, modulus = 2, 5
    for j in range(1, 129):
        assert h % 5 == 2 and (h*h+1) % modulus == 0
        baseline = 1+(1-h)**2
        assert baseline % 5 == 2
        assert check_gram(1, (1, 1-h), baseline) >= j
        next_modulus = 5*modulus
        roots = [h + a*modulus for a in range(5)
                 if ((h+a*modulus)**2+1) % next_modulus == 0]
        assert len(roots) == 1
        h, modulus = roots[0], next_modulus
    print("12 Lean-recurrence instances and 128 fixed-lift cases passed with exact integers/rationals.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact arithmetic checks.")
    main()
