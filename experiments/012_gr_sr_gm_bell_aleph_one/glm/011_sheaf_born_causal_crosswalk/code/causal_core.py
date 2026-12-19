"""Exact finite strict-poset diagnostics; no manifold or descent certificate."""
from collections import Counter
from fractions import Fraction

# MM reference values for R / binomial(n, 2), not R / n**2.
MM = {1: Fraction(1), 2: Fraction(1, 2), 3: Fraction(8, 35), 4: Fraction(1, 10)}


def validate(n, rel):
    if type(n) is not int or n <= 0:
        raise ValueError("positive integer carrier size required")
    if len(rel) != n or any(len(row) != n for row in rel):
        raise ValueError("relation must be square on the declared carrier")
    if any(type(v) is not bool for row in rel for v in row):
        raise ValueError("relation entries must be Boolean")
    for i in range(n):
        if rel[i][i]:
            raise ValueError("reflexive relation refused")
        for j in range(n):
            if rel[i][j] and rel[j][i]:
                raise ValueError("cycle refused")
            for k in range(n):
                if rel[i][j] and rel[j][k] and not rel[i][k]:
                    raise ValueError("non-transitive refused")


def ordering_fraction(n, rel):
    validate(n, rel)
    if n < 2:
        raise ValueError("ordering fraction undefined for fewer than two events")
    return Fraction(2 * sum(sum(row) for row in rel), n * (n - 1))


def longest_chain(n, rel):
    validate(n, rel)
    dp = [1] * n
    for _ in range(n):
        for i in range(n):
            for j in range(n):
                if rel[i][j]:
                    dp[j] = max(dp[j], dp[i] + 1)
    return max(dp)


def interval_count_histogram(n, rel):
    """Count strict comparable endpoint pairs by number of interior events."""
    validate(n, rel)
    return dict(Counter(
        sum(rel[i][k] and rel[k][j] for k in range(n))
        for i in range(n) for j in range(n) if rel[i][j]
    ))


def bd_action_2d(n, hist):
    """Dimensionless unsmeared 2D BD bracket, up to overall normalization."""
    if type(n) is not int or n <= 0:
        raise ValueError("positive integer carrier size required")
    if any(type(k) is not int or not 0 <= k <= n - 2
           or type(v) is not int or v < 0 for k, v in hist.items()):
        raise ValueError("invalid interior interval counts")
    if sum(hist.values()) > n * (n - 1) // 2:
        raise ValueError("too many comparable endpoint pairs")
    # This checks necessary histogram constraints, not realizability.
    return Fraction(n - 2 * hist.get(0, 0) + 4 * hist.get(1, 0)
                    - 2 * hist.get(2, 0))


def descent_verdict(singleton_valued):
    if type(singleton_valued) is not bool:
        raise ValueError("Boolean declaration required")
    return "INDETERMINATE" if singleton_valued else "CHECKABLE"


if __name__ == "__main__":
    chain = [[i < j for j in range(4)] for i in range(4)]
    anti = [[False] * 4 for _ in range(4)]
    diamond = [[False, True, True, True], [False, False, False, True],
               [False, False, False, True], [False] * 4]
    assert ordering_fraction(4, chain) == 1
    assert ordering_fraction(4, anti) == 0
    assert ordering_fraction(4, diamond) == Fraction(5, 6)
    assert longest_chain(4, chain) == 4 and longest_chain(4, anti) == 1
    assert longest_chain(4, diamond) == 3
    assert MM[1] == ordering_fraction(4, chain)
    assert interval_count_histogram(4, chain) == {0: 3, 1: 2, 2: 1}
    assert interval_count_histogram(4, anti) == {}
    assert interval_count_histogram(4, diamond) == {0: 4, 2: 1}
    assert bd_action_2d(4, interval_count_histogram(4, chain)) == 4
    assert bd_action_2d(4, interval_count_histogram(4, anti)) == 4
    assert bd_action_2d(4, interval_count_histogram(4, diamond)) == -6
    assert bd_action_2d(5, {3: 1}) == 5
    assert descent_verdict(True) == "INDETERMINATE"
    for bad in ([[True]], [[False, True], [True, False]], [[False, True]],
                [[0]], [[False, True, False], [False, False, True], [False]*3]):
        try:
            validate(len(bad), bad)
            raise AssertionError("bad accepted")
        except ValueError:
            pass
    for hist in ({0: 7}, {-1: 1}, {1: -1}, {3: 1}):
        try:
            bd_action_2d(4, hist)
            raise AssertionError("bad histogram accepted")
        except ValueError:
            pass
    print("PASS exact causal core controls")
