"""G15. Both receipt verifiers are true; jurisdiction and appeal bits differ."""


def verify_with(_r: int) -> bool:
    return True


def verify_without(_r: int) -> bool:
    return True


def jurisdiction_with(_r: int) -> bool:
    return True


def jurisdiction_without(_r: int) -> bool:
    return False


def appeal_with(_r: int) -> bool:
    return True


def appeal_without(_r: int) -> bool:
    return False


def main() -> None:
    for r in (0, 1, 7, 100):
        assert verify_with(r) is True
        assert verify_without(r) is True
        assert jurisdiction_with(r) is True
        assert jurisdiction_without(r) is False
        assert jurisdiction_with(r) != jurisdiction_without(r)
        assert appeal_with(r) is True
        assert appeal_without(r) is False
        assert appeal_with(r) != appeal_without(r)
    print("G15 ok")


if __name__ == "__main__":
    main()
