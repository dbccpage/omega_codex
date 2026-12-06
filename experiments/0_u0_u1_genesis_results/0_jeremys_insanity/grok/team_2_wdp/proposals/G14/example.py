"""G14. Covering inequality `L <= N * (2 * eps)` under the cell-width hypotheses."""


def covering(n: int, cell_width: int, eps: int, length: int) -> None:
    assert n >= 0
    assert cell_width <= 2 * eps
    assert length <= n * cell_width
    assert length <= n * (2 * eps)


def main() -> None:
    covering(4, 3, 2, 12)
    covering(0, 5, 3, 0)
    covering(1, 2, 1, 2)
    covering(3, -4, 0, -12)
    n, cell_width, eps, length = -1, -4, -1, 3
    assert cell_width <= 2 * eps
    assert length <= n * cell_width
    assert not (0 <= n)
    assert not (length <= n * (2 * eps))
    print("G14 ok")


if __name__ == "__main__":
    main()
