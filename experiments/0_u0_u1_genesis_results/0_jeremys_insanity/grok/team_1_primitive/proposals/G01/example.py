"""G01. Difference is a two-argument comparison. ZeroRelation is a predicate on its result."""

points = (False, True)


def difference(x, y):
    return x == y


def zero_relation(result):
    return result is True


assert difference(False, False) is True
assert difference(True, True) is True
assert difference(False, True) is False
assert difference(True, False) is False

for left in points:
    for right in points:
        result = difference(left, right)
        assert isinstance(result, bool)
        assert zero_relation(result) is (left == right)
