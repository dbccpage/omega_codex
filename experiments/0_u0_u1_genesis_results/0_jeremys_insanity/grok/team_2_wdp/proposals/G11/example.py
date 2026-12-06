"""G11. Integer branches of the two-center classifier."""


def classify(c0: int, c1: int, eps: int, y: int) -> str:
    if y <= c0 + eps and y < c1 - eps:
        return "DECIDE_0"
    if c1 - eps <= y and c0 + eps < y:
        return "DECIDE_1"
    return "ABSTAIN_NO_RULE"


def assert_far_left_decide_0() -> None:
    c0 = 0
    eps = 1
    c1 = 5
    y = -100
    assert c0 + 2 * eps < c1
    assert y < c0 + eps
    assert classify(c0, c1, eps, y) == "DECIDE_0"


def main() -> None:
    assert_far_left_decide_0()
    c0, c1, eps = 0, 5, 1
    assert c0 + 2 * eps < c1
    assert classify(c0, c1, eps, 1) == "DECIDE_0"
    assert classify(c0, c1, eps, 2) == "ABSTAIN_NO_RULE"
    assert classify(c0, c1, eps, 4) == "DECIDE_1"
    assert classify(c0, c1, eps, 10) == "DECIDE_1"
    for y in range(-30, 31):
        band0 = y <= c0 + eps and y < c1 - eps
        band1 = c1 - eps <= y and c0 + eps < y
        got = classify(c0, c1, eps, y)
        if band0:
            assert got == "DECIDE_0"
        elif band1:
            assert got == "DECIDE_1"
        else:
            assert got == "ABSTAIN_NO_RULE"
        if y < c0 + eps:
            assert got == "DECIDE_0"
        if y >= c1 - eps:
            assert got == "DECIDE_1"
        if c0 + eps < y < c1 - eps:
            assert got == "ABSTAIN_NO_RULE"
    print("G11 ok")


if __name__ == "__main__":
    main()
