"""G13. Overlap abstains. Under `c0 + eps < c1 - eps` that interval is empty."""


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
    c0, c1, eps = 0, 3, 2
    saw = False
    for y in range(c1 - eps, c0 + eps + 1):
        assert c1 - eps <= y <= c0 + eps
        assert classify(c0, c1, eps, y) == "ABSTAIN_NO_RULE"
        saw = True
    assert saw

    c0, c1, eps = 0, 5, 1
    assert c0 + eps < c1 - eps
    assert c0 + 2 * eps < c1
    assert c1 - eps > c0 + eps
    for y in range(-40, 41):
        assert not (c1 - eps <= y <= c0 + eps)
    assert_far_left_decide_0()

    for c0, c1, eps in ((0, 5, 1), (0, 3, 2), (-4, 4, 3), (2, 2, 0)):
        assert (c0 + eps < c1 - eps) == (c0 + 2 * eps < c1)
    print("G13 ok")


if __name__ == "__main__":
    main()
