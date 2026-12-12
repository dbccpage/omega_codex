"""Independent copy of the six-event regime kernel.

Classification: metatheory apparatus. Independently written; not proved
equivalent to 19L57G1 ``code/derivation/model.py``.

Supply presents a token and changes no admitted state. State changes
only through Admit* and Impose.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence, Union

Args = tuple[int, ...]
Inst = tuple[int, Args]
Pair = tuple[int, int]


class AdmissionError(ValueError):
    """An event is ill-formed relative to the current regime."""


@dataclass(frozen=True)
class Regime:
    data: tuple[str, ...]
    forms: tuple[int, ...]
    insts: frozenset[Inst]
    rules: frozenset[int]
    reqs: frozenset[Pair]

    def n_data(self) -> int:
        return len(self.data)


EMPTY = Regime((), (), frozenset(), frozenset(), frozenset())


@dataclass(frozen=True)
class Supply:
    token: str


@dataclass(frozen=True)
class AdmitDatum:
    token: str


@dataclass(frozen=True)
class AdmitForm:
    arity: int


@dataclass(frozen=True)
class AdmitInst:
    form: int
    args: Args


@dataclass(frozen=True)
class AdmitRuleAll:
    form: int


@dataclass(frozen=True)
class Impose:
    i: int
    j: int


Event = Union[Supply, AdmitDatum, AdmitForm, AdmitInst, AdmitRuleAll, Impose]


def _is_int(x: object) -> bool:
    return type(x) is int


def step(r: Regime, e: Event) -> Regime:
    if isinstance(e, Supply):
        return r
    if isinstance(e, AdmitDatum):
        if e.token in r.data:
            return r
        return Regime(r.data + (e.token,), r.forms, r.insts, r.rules, r.reqs)
    if isinstance(e, AdmitForm):
        if not _is_int(e.arity) or e.arity < 1:
            raise AdmissionError(f"form arity must be >= 1, got {e.arity}")
        return Regime(r.data, r.forms + (e.arity,), r.insts, r.rules, r.reqs)
    if isinstance(e, AdmitInst):
        if not _is_int(e.form) or not all(_is_int(a) for a in e.args):
            raise AdmissionError(f"instance form and arguments must be ints: {e!r}")
        if not (0 <= e.form < len(r.forms)):
            raise AdmissionError(f"unknown form {e.form}")
        if len(e.args) != r.forms[e.form]:
            raise AdmissionError(
                f"form {e.form} has arity {r.forms[e.form]}, got {len(e.args)} arguments"
            )
        if not all(0 <= a < len(r.data) for a in e.args):
            raise AdmissionError(f"instance arguments out of range: {e.args}")
        return Regime(r.data, r.forms, r.insts | {(e.form, e.args)}, r.rules, r.reqs)
    if isinstance(e, AdmitRuleAll):
        if not _is_int(e.form) or not (0 <= e.form < len(r.forms)):
            raise AdmissionError(f"unknown form {e.form}")
        return Regime(r.data, r.forms, r.insts, r.rules | {e.form}, r.reqs)
    if not isinstance(e, Impose):
        raise AdmissionError(f"unknown event {type(e).__name__}")
    if not (_is_int(e.i) and _is_int(e.j)) or not (0 <= e.i < e.j < len(r.data)):
        raise AdmissionError(f"requirement out of range: ({e.i}, {e.j})")
    return Regime(r.data, r.forms, r.insts, r.rules, r.reqs | {(e.i, e.j)})


def replay(history: Sequence[Event], base: Regime = EMPTY) -> Regime:
    r = base
    for e in history:
        r = step(r, e)
    return r


def certify(history: Sequence[Event], claimed: Regime, base: Regime = EMPTY) -> bool:
    """Replay equality of ``claimed`` with ``replay(history, base)``.

    A non-EMPTY ``base`` is this package's extra predicate. It is not
    sealed certify-from-EMPTY.
    """
    return replay(history, base) == claimed


GENESIS_L: tuple[Event, ...] = (
    Supply("<>"),
    Supply("<a>"),
    Supply("<a>"),
    Supply("<ab>"),
    AdmitDatum("<a>"),
    AdmitDatum("<ab>"),
)

GENESIS_F: tuple[Event, ...] = (
    Supply("<>"),
    AdmitDatum("<>"),
    Supply("<a>"),
    Supply("<a>"),
    Supply("<ab>"),
    AdmitDatum("<a>"),
    AdmitDatum("<ab>"),
)
