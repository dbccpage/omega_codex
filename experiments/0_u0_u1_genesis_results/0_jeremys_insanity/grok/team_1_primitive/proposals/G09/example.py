before = (False, False)
after = (False, True)


def fst_comparison(p, q):
    return p[0] != q[0]


def snd_comparison(p, q):
    return p[1] != q[1]


assert fst_comparison(before, after) is False
assert snd_comparison(before, after) is True
