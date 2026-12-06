"""G02. Sameness of x and y is the zero test of the comparison of x and y."""

points = (False, True)


def comparison(x, y):
    return (x, y)


def zero_test(result):
    return result[0] == result[1]


def sameness(x, y):
    return zero_test(comparison(x, y))


for left in points:
    for right in points:
        assert sameness(left, right) is zero_test(comparison(left, right))
        assert sameness(left, right) is (left == right)
