class CallableBool:
    """A boolean value that can also be called as a nullary method for backward compatibility."""

    __slots__ = ("_val",)

    def __init__(self, val: bool) -> None:
        self._val = bool(val)

    def __bool__(self) -> bool:
        return self._val

    def __call__(self) -> bool:
        return self._val

    def __eq__(self, other: object) -> bool:
        if isinstance(other, CallableBool):
            return self._val == other._val
        if isinstance(other, bool):
            return self._val is other
        if isinstance(other, int):
            return int(self._val) == other
        return False

    def __repr__(self) -> str:
        return repr(self._val)

    def __hash__(self) -> int:
        return hash(self._val)


__all__ = ["CallableBool"]
