"""G03. Diagonal zero plus an off-diagonal failure separates the two inputs."""


def same_bit(x, y):
    return x is y


def bit_zero(result):
    return result is True


def separates(x, y):
    diagonal = bit_zero(same_bit(x, x))
    off = not bit_zero(same_bit(x, y))
    if diagonal and off:
        assert x != y
        return True
    return False


assert bit_zero(same_bit(False, False))
assert not bit_zero(same_bit(False, True))
assert separates(False, True)

assert bit_zero(same_bit(True, True))
assert not bit_zero(same_bit(True, False))
assert separates(True, False)

assert not separates(False, False)
assert not separates(True, True)
