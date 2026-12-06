"""G33. A coboundary on three points sums to zero. Loop value 1 is not one."""

def coboundary(g, x, y):
    return g[x] - g[y]


def triangle(g):
    return coboundary(g, 0, 1) + coboundary(g, 1, 2) + coboundary(g, 2, 0)


sample = {0: 0, 1: 2, 2: 5}

assert coboundary(sample, 0, 1) == -2
assert coboundary(sample, 1, 2) == -3
assert coboundary(sample, 2, 0) == 5
assert triangle(sample) == 0
assert coboundary(sample, 0, 0) == 0
assert coboundary(sample, 0, 0) != 1

for gx in range(-3, 4):
    for gy in range(-3, 4):
        for gz in range(-3, 4):
            assignment = {0: gx, 1: gy, 2: gz}
            assert triangle(assignment) == 0
            assert coboundary(assignment, 0, 0) != 1
