"""G05. One point whose self-comparison is outside zero is not sameness with itself."""

point = ()
carrier = (point,)


def comparison(_x, _y):
    return ()


def is_zero(_result):
    return False


def sameness(x, y):
    return is_zero(comparison(x, y))


assert len(carrier) == 1
assert all(y == point for y in carrier)
assert point == point
assert is_zero(comparison(point, point)) is False
assert sameness(point, point) is False
