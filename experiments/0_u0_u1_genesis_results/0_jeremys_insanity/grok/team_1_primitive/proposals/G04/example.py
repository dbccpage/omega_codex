"""G04. On Bool, compare by ordered pairs and count a pair as zero iff its components agree.

The offer is only False. Sameness is symmetric and transitive.
False is a nothingness witness against that offer, and not a somethingness witness.
"""

points = (False, True)


def comparison(x, y):
    return (x, y)


def is_zero(result):
    return result[0] == result[1]


def offered(y):
    return y is False


def sameness(x, y):
    return is_zero(comparison(x, y))


assert comparison(False, False) == (False, False)
assert comparison(False, True) == (False, True)
assert comparison(True, False) == (True, False)
assert comparison(True, True) == (True, True)

for left in points:
    for right in points:
        assert sameness(left, right) is (left == right)
        if sameness(left, right):
            assert sameness(right, left)
        for third in points:
            if sameness(left, right) and sameness(right, third):
                assert sameness(left, third)

assert offered(False)
assert not offered(True)

nothingness = any(offered(y) for y in points) and all(
    sameness(False, y) for y in points if offered(y)
)
assert nothingness

somethingness = any(offered(y) and not sameness(False, y) for y in points)
assert not somethingness
