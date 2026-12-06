"""G12. Separated centers: noise inside `eps` stays on its own cell."""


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


def assert_separated(c0: int, c1: int, eps: int) -> None:
    assert c0 + 2 * eps < c1
    assert eps >= 0
    for e in range(-eps, eps + 1):
        assert -eps <= e <= eps
        assert classify(c0, c1, eps, c0 + e) == "DECIDE_0"
        assert classify(c0, c1, eps, c1 + e) == "DECIDE_1"


def main() -> None:
    assert_separated(0, 10, 2)
    assert_separated(-3, 4, 1)
    assert_separated(5, 6, 0)
    assert_far_left_decide_0()
    print("G12 ok")


if __name__ == "__main__":
    main()
