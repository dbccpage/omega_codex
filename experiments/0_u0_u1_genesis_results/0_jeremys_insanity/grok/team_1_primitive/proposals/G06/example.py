def counts_as_zero(result):
    return result is False


def compare(x, y):
    return x != y


fixed_input = False
alternative_0 = False
alternative_1 = True

assert counts_as_zero(compare(fixed_input, alternative_0))
assert not counts_as_zero(compare(alternative_0, alternative_1))
assert alternative_0 != alternative_1
