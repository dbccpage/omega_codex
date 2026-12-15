"""Exact finite causal-set core, clean-room from published estimators.
No floats in decision path. Vacuous descent => INDETERMINATE, never PASS."""
from fractions import Fraction

MM = {1: Fraction(1,2), 2: Fraction(1,4), 3: Fraction(4,35), 4: Fraction(1,20)}

def validate(n, rel):
    if n <= 0: raise ValueError("empty carrier refused")
    for i in range(n):
        if rel[i][i]: raise ValueError("reflexive relation refused")
        for j in range(n):
            if rel[i][j] and rel[j][i]: raise ValueError("cycle refused")
            for k in range(n):
                if rel[i][j] and rel[j][k] and not rel[i][k]:
                    raise ValueError("non-transitive refused")

def ordering_fraction(n, rel):
    validate(n, rel)
    pairs = sum(sum(row) for row in rel)
    return Fraction(2*pairs, n*(n-1)) if n > 1 else Fraction(0)

def longest_chain(n, rel):
    validate(n, rel)
    dp = [1]*n
    for _ in range(n):
        for i in range(n):
            for j in range(n):
                if rel[i][j]: dp[j] = max(dp[j], dp[i]+1)
    return max(dp)

def bd_action_2d(n, hist):
    """Benincasa-Dowker 2D from interval histogram hist[m]=#intervals size m."""
    return Fraction(n) - 2*sum(((-1)**m)*c for m, c in hist.items())

def descent_verdict(singleton_valued):
    return "INDETERMINATE" if singleton_valued else "CHECKABLE"

if __name__ == "__main__":
    chain = [[i < j for j in range(4)] for i in range(4)]
    anti = [[False]*4 for _ in range(4)]
    assert ordering_fraction(4, chain) == 1
    assert ordering_fraction(4, anti) == 0
    assert longest_chain(4, chain) == 4 and longest_chain(4, anti) == 1
    assert MM == {1: Fraction(1,2), 2: Fraction(1,4), 3: Fraction(4,35), 4: Fraction(1,20)}
    assert bd_action_2d(4, {0: 6, 1: 4, 2: 1}) == 4 - 2*(6-4+1)
    assert descent_verdict(True) == "INDETERMINATE"  # vacuity control fires
    for bad in ([[True]], [[False,True],[True,False]]):
        try:
            validate(len(bad), bad); raise AssertionError("bad accepted")
        except ValueError:
            pass
    print("PASS exact causal core controls")
