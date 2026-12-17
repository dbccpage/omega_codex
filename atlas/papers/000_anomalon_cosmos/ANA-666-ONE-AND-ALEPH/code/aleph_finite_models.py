from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from enum import Enum
from functools import lru_cache
from typing import TypeVar


StageT = TypeVar("StageT")
ReportT = TypeVar("ReportT")
DemandT = TypeVar("DemandT")


class Refused(Enum):
    CONTAINER = "container"
    SPACE = "space"
    TIME = "time"
    DISTANCE = "distance"
    DIMENSION = "dimension"
    METRIC = "metric"
    OBJECT = "object"
    NAME = "name"
    NUMBER = "number"
    SET = "set"
    TYPE_CARRIER = "typeCarrier"
    CATEGORY = "category"
    OBSERVER = "observer"
    WITNESS = "witness"
    PARTICIPANT = "participant"
    INSIDE = "inside"
    OUTSIDE = "outside"
    HERE = "here"
    THERE = "there"
    BEFORE = "before"
    AFTER = "after"
    NOW = "now"
    IDENTITY = "identity"
    DIFFERENCE = "difference"
    RELATION = "relation"
    US = "us"
    YOU = "you"
    I = "i"
    SINGLETON = "singleton"
    TOTALITY = "totality"
    SUBSTANCE = "substance"
    STATE = "state"
    UNITY_OF_PARTS = "unityOfParts"


class Encoding(Enum):
    FIELDLESS_CARRIER = "fieldlessCarrier"
    EMPTY_CARRIER = "emptyCarrier"
    NUMERAL_ONE = "numeralOne"
    SINGLETON = "singleton"
    TERMINAL = "terminal"
    TOTALITY = "totality"
    SUBSTANCE = "substance"
    STATE = "state"
    UNITY_OF_PARTS = "unityOfParts"
    ALEPH_MARK = "alephMark"
    TRIVIAL_RELATION = "trivialRelation"
    DIRECTED_ON_BOOL = "directedOnBool"


_EXPOSURES: dict[Encoding, tuple[Refused, ...]] = {
    Encoding.FIELDLESS_CARRIER: (
        Refused.TYPE_CARRIER,
        Refused.NAME,
        Refused.OBJECT,
        Refused.IDENTITY,
    ),
    Encoding.EMPTY_CARRIER: (
        Refused.TYPE_CARRIER,
        Refused.NAME,
        Refused.CONTAINER,
    ),
    Encoding.NUMERAL_ONE: (Refused.NUMBER, Refused.NAME),
    Encoding.SINGLETON: (
        Refused.SET,
        Refused.SINGLETON,
        Refused.OBJECT,
        Refused.IDENTITY,
    ),
    Encoding.TERMINAL: (
        Refused.CATEGORY,
        Refused.OBJECT,
        Refused.IDENTITY,
    ),
    Encoding.TOTALITY: (Refused.TOTALITY, Refused.OBJECT),
    Encoding.SUBSTANCE: (Refused.SUBSTANCE, Refused.OBJECT),
    Encoding.STATE: (Refused.STATE, Refused.OBJECT),
    Encoding.UNITY_OF_PARTS: (
        Refused.UNITY_OF_PARTS,
        Refused.OBJECT,
        Refused.RELATION,
    ),
    Encoding.ALEPH_MARK: (
        Refused.TYPE_CARRIER,
        Refused.NAME,
        Refused.OBJECT,
        Refused.IDENTITY,
    ),
    Encoding.TRIVIAL_RELATION: (
        Refused.RELATION,
        Refused.TYPE_CARRIER,
        Refused.NAME,
    ),
    Encoding.DIRECTED_ON_BOOL: (
        Refused.DIFFERENCE,
        Refused.RELATION,
        Refused.TYPE_CARRIER,
        Refused.NAME,
    ),
}

MIN_EXPOSURE = 2


def exposed(encoding: Encoding) -> tuple[Refused, ...]:
    return _EXPOSURES[encoding]


def _require_natural(value: int, name: str) -> None:
    if not isinstance(value, int) or isinstance(value, bool) or value < 0:
        raise ValueError(f"{name} must be a non-negative integer")


class Mark(Enum):
    LO = "lo"
    HI = "hi"


def mark_difference(left: Mark, right: Mark) -> bool:
    return left is not right


def _natural_sub(left: int, right: int) -> int:
    return max(left - right, 0)


def near(left: int, right: int) -> bool:
    _require_natural(left, "left")
    _require_natural(right, "right")
    return _natural_sub(left, right) <= 1 and _natural_sub(right, left) <= 1


def separated(left: int, right: int) -> bool:
    return not near(left, right)


@dataclass(frozen=True)
class MemoryHistory:
    values: tuple[bool, ...]
    removed_index: int

    def __post_init__(self) -> None:
        _require_natural(self.removed_index, "removed_index")
        if not isinstance(self.values, tuple):
            raise TypeError("memory values must be an immutable tuple")
        if any(not isinstance(value, bool) for value in self.values):
            raise TypeError("memory values must be booleans")


def xor_parity(values: Iterable[bool]) -> bool:
    parity = False
    for value in values:
        if not isinstance(value, bool):
            raise TypeError("parity values must be booleans")
        parity ^= value
    return parity


def memory_report(history: MemoryHistory) -> tuple[tuple[bool, ...], bool]:
    remaining = (
        history.values[: history.removed_index]
        + history.values[history.removed_index + 1 :]
    )
    return remaining, xor_parity(history.values)


MEMORY_A = MemoryHistory((False, True, True), 0)
MEMORY_B = MemoryHistory((True, False, True), 1)


class WolandGlyph(Enum):
    A = "gA"
    B = "gB"


WolandExpression = tuple[WolandGlyph, ...]


@dataclass(frozen=True)
class Admit:
    expression: WolandExpression


@dataclass(frozen=True)
class Withdraw:
    expression: WolandExpression


@dataclass(frozen=True)
class OtherEvent:
    pass


HistoryEvent = Admit | Withdraw | OtherEvent


def available(
    history: Iterable[HistoryEvent], expression: WolandExpression
) -> bool:
    state = False
    for event in history:
        match event:
            case Admit(candidate):
                if candidate == expression:
                    state = True
            case Withdraw(candidate):
                if candidate == expression:
                    state = False
            case OtherEvent():
                pass
            case _:
                raise TypeError(f"unsupported history event: {event!r}")
    return state


def available_after_any_withdrawal(
    history: Iterable[HistoryEvent], expression: WolandExpression
) -> bool:
    events = tuple(history)
    withdrawn = any(
        isinstance(event, Withdraw) and event.expression == expression
        for event in events
    )
    return available(events, expression) and not withdrawn


def glyph_count(history: Iterable[HistoryEvent]) -> int:
    events = tuple(history)
    return int(available(events, (WolandGlyph.A,))) + int(
        available(events, (WolandGlyph.B,))
    )


class WordGlyph(Enum):
    A = "a"
    B = "b"


WordStage = tuple[WordGlyph, ...]


def length_view(stage: WordStage) -> int:
    return len(stage)


def contains_b(stage: WordStage) -> bool:
    return WordGlyph.B in stage


def collision(
    report: Callable[[StageT], ReportT],
    demand: Callable[[StageT], DemandT],
    left: StageT,
    right: StageT,
) -> bool:
    return report(left) == report(right) and demand(left) != demand(right)


def cosmos_checks() -> tuple[tuple[str, bool], ...]:
    admitted_then_withdrawn_then_readmitted = (
        Admit(()),
        Withdraw(()),
        Admit(()),
    )
    return (
        (
            "irreflexive mark difference",
            mark_difference(Mark.LO, Mark.LO) is False,
        ),
        (
            "tolerance is not transitive",
            not separated(10, 11)
            and not separated(11, 12)
            and separated(10, 12),
        ),
        (
            "clean-parity memory collision",
            memory_report(MEMORY_A) == memory_report(MEMORY_B),
        ),
        ("distinct memory originals", MEMORY_A.values != MEMORY_B.values),
        (
            "readmission vs permanent withdrawal",
            available(admitted_then_withdrawn_then_readmitted, ())
            and not available_after_any_withdrawal(
                admitted_then_withdrawn_then_readmitted, ()
            ),
        ),
        (
            "withdrawal shrinks inventory",
            glyph_count((Admit((WolandGlyph.A,)), Withdraw((WolandGlyph.A,))))
            == 0,
        ),
    )


def cells(n: int) -> tuple[tuple[int, int], ...]:
    _require_natural(n, "n")
    return tuple((a, b) for b in range(n + 1) for a in range(b, -1, -1))


class TableMode(Enum):
    ALL = "all"
    CLOSED = "closed"
    UNIT = "unit"
    BOTH = "both"
    UPPER = "upper"
    BASE = "base"


def _at_cell(n: int, table: tuple[int, ...], a: int, b: int) -> int:
    index = a * (n + 1) + b
    return table[index] if 0 <= index < len(table) else 0


def _ek(n: int, table: tuple[int, ...]) -> bool:
    for x in range(n + 1):
        for u in range(n + 1):
            for v in range(u, n + 1):
                left = _at_cell(n, table, u, v)
                right = _at_cell(
                    n,
                    table,
                    _at_cell(n, table, x, u),
                    _at_cell(n, table, x, v),
                )
                if left > right:
                    return False
    return True


def table_count(n: int, mode: TableMode) -> int:
    _require_natural(n, "n")
    if not isinstance(mode, TableMode):
        raise TypeError("mode must be a TableMode")
    ordered_cells = cells(n)
    initial = (0,) * ((n + 1) ** 2)

    @lru_cache(maxsize=None)
    def count_from(index: int, table: tuple[int, ...]) -> int:
        if index == len(ordered_cells):
            if mode in (TableMode.ALL, TableMode.UNIT, TableMode.BASE):
                return 1
            return int(_ek(n, table))

        a, b = ordered_cells[index]
        if a == b:
            lower = 1
        else:
            lower = max(
                _at_cell(n, table, a + 1, b),
                _at_cell(n, table, a, b - 1),
            )
        upper = max(1, b) if mode is TableMode.BASE else n
        total = 0
        for value in range(lower, upper + 1):
            if (
                a == 1
                and mode not in (TableMode.ALL, TableMode.CLOSED)
                and value != b
            ):
                continue
            if a == 0 and mode is TableMode.UPPER and value != n:
                continue
            next_values = list(table)
            next_values[a * (n + 1) + b] = value
            total += count_from(index + 1, tuple(next_values))
        return total

    return count_from(0, initial)


def partition_count(n: int) -> int:
    _require_natural(n, "n")
    edge_count = n * (n - 1) // 2
    vertices = range(n)
    good = 0
    for mask in range(1 << edge_count):
        def edge(left: int, right: int) -> bool:
            if left == right:
                return False
            high, low = max(left, right), min(left, right)
            bit_index = high * (high - 1) // 2 + low
            return bool(mask & (1 << bit_index))

        if all(
            edge(left, right)
            or all(edge(left, other) == edge(right, other) for other in vertices)
            for left in vertices
            for right in vertices
        ):
            good += 1
    return good


def extension_count(n: int, marked: bool) -> int:
    _require_natural(n, "n")
    if not isinstance(marked, bool):
        raise TypeError("marked must be a boolean")

    candidates = tuple(cell for cell in cells(n) if cell[0] > 0)
    predecessors: list[tuple[int, int]] = []
    for index, cell in enumerate(candidates):
        needed = 0
        for other_index, other in enumerate(candidates):
            if (
                other != cell
                and cell[0] <= other[0]
                and other[1] <= cell[1]
            ):
                needed += 1 << other_index
        predecessors.append((1 << index, needed))

    layer = {1 if marked else 0: 1}
    remaining = max(len(candidates) - int(marked), 0)
    for _ in range(remaining):
        next_layer: dict[int, int] = {}
        for mask, ways in layer.items():
            for bit, needed in predecessors:
                if mask & bit == 0 and mask & needed == needed:
                    next_mask = mask + bit
                    next_layer[next_mask] = next_layer.get(next_mask, 0) + ways
        layer = next_layer
    return layer.get((1 << len(candidates)) - 1, 0)


def finite_checks_pass() -> bool:
    return all(passed for _, passed in cosmos_checks())
