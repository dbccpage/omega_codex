"""Demand register, xrx screen, and closed eight-letter tape.

AuthorityEffect: None.
authorized_by: None.

Terms: the register holds_on exact int or fractions.Fraction counts.
s_next = s - d + b. The tape supplies_terms a Receipt.
Lambda requires all nine up-lift bits. A missing exhaustion trace is NoLiftLaundering.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Mapping, Sequence

from .fold import (
    AUTHORITY_EFFECT,
    AUTHORIZED_BY,
    CONFLICTING_ACTION_ID,
    FRESH_ACTION_ID,
    IDEMPOTENT_ACTION_ID,
    EventFold,
    FoldEvent,
    Refusal,
    exact_quantity,
)

LEGAL_CHANGES = frozenset({"identify", "remove_assertion", "add_term", "add_assertion"})
XRX_CHANGES = frozenset({"xrx", "add_xrx"})

CLOSED_TAPE = frozenset({"E", "R", "C", "I", "Lambda", "D", "M", "T"})
_LAMBDA_ALIASES = frozenset({"Lambda", "Λ"})

UP_LIFT_BITS = (
    "exhaustion_trace",
    "refusal_or_failure_witness",
    "generator_traceability",
    "preservation",
    "conservativity",
    "obstruction_resolution",
    "minimality",
    "replayability",
    "authority_preservation",
)

REFUSAL_REASONS = frozenset(
    {
        "REFUSED_INVALID_WITNESS",
        "REFUSED_BUDGET_EXHAUSTED",
        "REFUSED_NON_ZERO_CURL",
        "REFUSED_UNLICENSED_LIFT",
        "REFUSED_LIFT_TRIGGER",
        "REFUSED_MISSING_LOSS_LEDGER",
        "REFUSED_MISSING_RECEIPT",
        "REFUSED_REQUIRES_LIFT",
        "REFUSED_DETECTOR_INADEQUATE",
        "REFUSED_OPEN_OBSTRUCTION",
    }
)

_TAPE_HOLDS = ("Terms", "DDC", "predecessor_digest", "NoLiftLaundering", "s_next")
_TAPE_SUPPLIES = ("Receipt", "head_digest", "idempotent_action_id", "conflicting_action_id")


def s_next(s: object, d: object, b: object) -> int | Fraction:
    """Next stock is s - d + b on int or fractions.Fraction."""
    stock = exact_quantity(s, "s")
    discharged = exact_quantity(d, "d")
    born = exact_quantity(b, "b")
    return exact_quantity(stock - discharged + born, "s_next")


def screen_change(change: object) -> str:
    """Refuse xrx. Other names must be one of the four legal changes or empty."""
    if type(change) is not str:
        raise Refusal("unknown_change", type_name=type(change).__name__)
    if change in XRX_CHANGES:
        raise Refusal("xrx")
    if change and change not in LEGAL_CHANGES:
        raise Refusal("unknown_change")
    return change


def _str_set(value: object) -> frozenset[str]:
    if type(value) not in (set, frozenset, tuple, list):
        raise Refusal("demand_item_type", type_name=type(value).__name__)
    names: list[str] = []
    for item in value:
        if type(item) is not str:
            raise Refusal("demand_item_type", type_name=type(item).__name__)
        names.append(item)
    return frozenset(names)


def _nonnegative(value: object, field_name: str) -> int | Fraction:
    quantity = exact_quantity(value, field_name)
    if quantity < 0:
        raise Refusal("negative_quantity")
    return quantity


def _weight_table(weights: object, needed: frozenset[str]) -> dict[str, int | Fraction]:
    if type(weights) is not dict:
        raise Refusal("weight_type", type_name=type(weights).__name__)
    table: dict[str, int | Fraction] = {}
    for key, item in weights.items():
        if type(key) is not str:
            raise Refusal("demand_item_type", type_name=type(key).__name__)
        table[key] = _nonnegative(item, "weight")
    for name in needed:
        if name not in table:
            raise Refusal("weight_missing")
    return table


def _sum_weights(names: frozenset[str], table: Mapping[str, int | Fraction]) -> int | Fraction:
    total: int | Fraction = 0
    for name in sorted(names):
        total = exact_quantity(total + table[name], "weight")
    return total


@dataclass(frozen=True, slots=True)
class DemandAccount:
    previous: frozenset[str]
    discharged: frozenset[str]
    born: frozenset[str]
    remaining: frozenset[str]
    nxt: frozenset[str]
    s: int | Fraction
    d: int | Fraction
    b: int | Fraction
    s_next: int | Fraction


def demand_account(
    previous: object,
    discharged: object,
    born: object,
    weights: object | None = None,
) -> DemandAccount:
    """Survivors plus births. Counts obey s_next = s - d + b."""
    prev = _str_set(previous)
    gone = _str_set(discharged)
    births = _str_set(born)
    if not gone <= prev:
        raise Refusal("discharged_not_subset")
    remaining = prev - gone
    if births & remaining:
        raise Refusal("birth_meets_remaining")
    nxt = remaining | births
    if weights is None:
        s: int | Fraction = len(prev)
        d: int | Fraction = len(gone)
        b: int | Fraction = len(births)
        expected: int | Fraction = len(nxt)
    else:
        table = _weight_table(weights, prev | births)
        s = _sum_weights(prev, table)
        d = _sum_weights(gone, table)
        b = _sum_weights(births, table)
        expected = _sum_weights(nxt, table)
    nxt_value = s_next(s, d, b)
    if nxt_value != expected:
        raise Refusal("count_mismatch")
    return DemandAccount(
        previous=prev,
        discharged=gone,
        born=births,
        remaining=remaining,
        nxt=nxt,
        s=s,
        d=d,
        b=b,
        s_next=nxt_value,
    )


def account_body(account: DemandAccount) -> dict[str, object]:
    return {
        "b": account.b,
        "born": account.born,
        "d": account.d,
        "discharged": account.discharged,
        "nxt": account.nxt,
        "previous": account.previous,
        "remaining": account.remaining,
        "s": account.s,
        "s_next": account.s_next,
    }


@dataclass(frozen=True, slots=True)
class DemandRegister:
    items: frozenset[str]
    stock: int | Fraction

    @staticmethod
    def open(items: object, weights: object | None = None) -> DemandRegister:
        names = _str_set(items)
        account = demand_account(names, (), (), weights)
        return DemandRegister(names, account.s)

    def apply(
        self,
        discharged: object,
        born: object,
        weights: object | None = None,
    ) -> tuple[DemandRegister, DemandAccount]:
        account = demand_account(self.items, discharged, born, weights)
        if account.s != self.stock:
            raise Refusal("count_mismatch")
        return DemandRegister(account.nxt, account.s_next), account


@dataclass(frozen=True, slots=True)
class DemandEvent:
    action_id: str
    discharged: tuple[str, ...] | frozenset[str]
    born: tuple[str, ...] | frozenset[str]
    weights: tuple[tuple[str, int | Fraction], ...] | None = None


def replay_demands(
    register: DemandRegister,
    events: Sequence[DemandEvent],
) -> tuple[EventFold, DemandRegister]:
    """Fold demand events. The same action id replays against its first prior state."""
    fold = EventFold.genesis(holds_on=_TAPE_HOLDS, supplies_terms=_TAPE_SUPPLIES)
    current = register
    prior_state: dict[str, DemandRegister] = {}
    for event in events:
        if type(event.action_id) is not str or event.action_id == "":
            raise Refusal("action_id", type_name=type(event.action_id).__name__)
        weights = None if event.weights is None else dict(event.weights)
        base = prior_state.get(event.action_id, current)
        nxt, account = base.apply(event.discharged, event.born, weights)
        folded = FoldEvent(event.action_id, fold.head_digest, account_body(account))
        applied = fold.apply(folded)
        fold = applied.fold
        if applied.kind == FRESH_ACTION_ID:
            prior_state[event.action_id] = current
            current = nxt
    return fold, current


def normalize_letter(raw: object) -> str:
    if type(raw) is not str:
        raise Refusal("closed_alphabet", type_name=type(raw).__name__)
    if raw in _LAMBDA_ALIASES:
        return "Lambda"
    if raw in CLOSED_TAPE:
        return raw
    raise Refusal("closed_alphabet")


def _bit_map(raw: object) -> dict[str, bool]:
    if raw is None:
        raise Refusal("NoLiftLaundering")
    if type(raw) is dict:
        pairs = tuple(raw.items())
    elif type(raw) is tuple or type(raw) is list:
        pairs = tuple(raw)
    else:
        raise Refusal("up_lift_bit_set", type_name=type(raw).__name__)
    if len(pairs) != len(UP_LIFT_BITS):
        raise Refusal("up_lift_bit_set")
    out: dict[str, bool] = {}
    for pair in pairs:
        if type(pair) is not tuple or len(pair) != 2:
            raise Refusal("up_lift_bit_set")
        name, bit = pair
        if type(name) is not str or name not in UP_LIFT_BITS or name in out:
            raise Refusal("up_lift_bit_set")
        if type(bit) is not bool:
            raise Refusal("up_lift_bit_not_bool")
        out[name] = bit
    if set(out) != set(UP_LIFT_BITS):
        raise Refusal("up_lift_bit_set")
    return out


def checked_lift_bits(raw: object) -> tuple[tuple[str, bool], ...]:
    """All nine bits must be True. A false exhaustion trace is NoLiftLaundering."""
    mapping = _bit_map(raw)
    if mapping["exhaustion_trace"] is not True:
        raise Refusal("NoLiftLaundering")
    for name in UP_LIFT_BITS:
        if mapping[name] is not True:
            raise Refusal("REFUSED_UNLICENSED_LIFT")
    return tuple((name, True) for name in UP_LIFT_BITS)


def _carrier(value: object) -> str:
    if type(value) is not str:
        raise Refusal("carrier_type", type_name=type(value).__name__)
    return value


@dataclass(frozen=True, slots=True)
class TapeMetrics:
    phi_1: int | Fraction
    gamma_2: int | Fraction
    residual: int | Fraction
    carrier: str


def _metrics(value: object) -> TapeMetrics:
    if type(value) is not TapeMetrics:
        raise Refusal("letter_law", type_name=type(value).__name__)
    return TapeMetrics(
        _nonnegative(value.phi_1, "phi_1"),
        _nonnegative(value.gamma_2, "gamma_2"),
        _nonnegative(value.residual, "residual"),
        _carrier(value.carrier),
    )


def metrics(phi_1: object, gamma_2: object, residual: object, carrier: str) -> TapeMetrics:
    return _metrics(TapeMetrics(phi_1, gamma_2, residual, carrier))


def _mass(row: TapeMetrics) -> int | Fraction:
    return exact_quantity(row.phi_1 + row.gamma_2, "mass")


def _identical(left: TapeMetrics, right: TapeMetrics) -> bool:
    return (
        left.phi_1 == right.phi_1
        and left.gamma_2 == right.gamma_2
        and left.residual == right.residual
        and left.carrier == right.carrier
    )


def _loss_ledger(items: object) -> tuple[str, ...]:
    if type(items) not in (tuple, list):
        raise Refusal("REFUSED_MISSING_LOSS_LEDGER", type_name=type(items).__name__)
    out: list[str] = []
    for item in items:
        if type(item) is not str or item == "":
            raise Refusal("REFUSED_MISSING_LOSS_LEDGER", type_name=type(item).__name__)
        out.append(item)
    return tuple(out)


def _m_reason(reason: object) -> str:
    if reason is None:
        raise Refusal("REFUSED_MISSING_RECEIPT")
    if type(reason) is not str or reason not in REFUSAL_REASONS:
        raise Refusal("REFUSED_INVALID_WITNESS")
    return reason


def _require_letter_law(
    letter: str,
    before: TapeMetrics,
    after: TapeMetrics,
    ledger: tuple[str, ...],
) -> None:
    if letter != "D" and len(ledger) != 0:
        raise Refusal("letter_law")
    if letter == "C":
        if after.carrier == "" or after.carrier == before.carrier:
            raise Refusal("letter_law")
        if _mass(after) < _mass(before):
            raise Refusal("letter_law")
        return
    if letter == "I":
        if not _identical(before, after):
            raise Refusal("letter_law")
        return
    if letter == "R":
        if (
            after.carrier != before.carrier
            or after.phi_1 != before.phi_1
            or after.gamma_2 != before.gamma_2
        ):
            raise Refusal("letter_law")
        return
    if letter == "E":
        if before.gamma_2 > 0:
            raise Refusal("REFUSED_OPEN_OBSTRUCTION")
        if (
            after.carrier != before.carrier
            or after.phi_1 != 0
            or after.gamma_2 != 0
            or after.residual != 0
        ):
            raise Refusal("letter_law")
        return
    if letter == "D":
        if len(ledger) == 0:
            raise Refusal("REFUSED_MISSING_LOSS_LEDGER")
        if after.phi_1 > before.phi_1 or after.gamma_2 > before.gamma_2:
            raise Refusal("letter_law")
        if not (after.phi_1 < before.phi_1 or after.gamma_2 < before.gamma_2):
            raise Refusal("letter_law")
        return
    if letter == "Lambda":
        if after.carrier == "" or after.carrier == before.carrier:
            raise Refusal("letter_law")
        return
    if letter == "M":
        if not _identical(before, after):
            raise Refusal("letter_law")
        return
    if letter == "T":
        if not _identical(before, after):
            raise Refusal("letter_law")
        if after.gamma_2 != 0:
            raise Refusal("REFUSED_OPEN_OBSTRUCTION")
        if after.phi_1 != 0 or after.residual != 0:
            raise Refusal("REFUSED_REQUIRES_LIFT")
        return
    raise Refusal("closed_alphabet")


def _step_body(
    letter: str,
    before: TapeMetrics,
    after: TapeMetrics,
    ledger: tuple[str, ...],
    reason: str | None,
    bits: tuple[tuple[str, bool], ...] | None,
) -> dict[str, object]:
    return {
        "after": {
            "carrier": after.carrier,
            "gamma_2": after.gamma_2,
            "phi_1": after.phi_1,
            "residual": after.residual,
        },
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": AUTHORIZED_BY,
        "before": {
            "carrier": before.carrier,
            "gamma_2": before.gamma_2,
            "phi_1": before.phi_1,
            "residual": before.residual,
        },
        "letter": letter,
        "loss_ledger": list(ledger),
        "refusal_reason": reason,
        "up_lift_bits": None if bits is None else list(bits),
    }


@dataclass(frozen=True, slots=True)
class TapeStep:
    action_id: str
    letter: str
    before: TapeMetrics
    after: TapeMetrics
    predecessor_digest: str
    loss_ledger: tuple[str, ...] = ()
    refusal_reason: str | None = None
    up_lift_bits: tuple[tuple[str, bool], ...] | None = None
    authority_effect: str = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY


@dataclass(frozen=True, slots=True)
class TapeLog:
    metrics: TapeMetrics
    fold: EventFold
    letters: tuple[str, ...]
    terminal: bool

    def receipt(self):
        return self.fold.receipt()


def open_tape(phi_1: object, gamma_2: object, residual: object, carrier: str) -> TapeLog:
    return TapeLog(
        metrics(phi_1, gamma_2, residual, carrier),
        EventFold.genesis(holds_on=_TAPE_HOLDS, supplies_terms=_TAPE_SUPPLIES),
        (),
        False,
    )


def append_step(log: TapeLog, step: TapeStep) -> TapeLog:
    """Append one tape step, or record an idempotent or conflicting action id."""
    if step.authority_effect != AUTHORITY_EFFECT or step.authorized_by is not None:
        raise Refusal("authority_effect", fold=log.fold)
    letter = normalize_letter(step.letter)
    before = _metrics(step.before)
    after = _metrics(step.after)
    ledger = _loss_ledger(step.loss_ledger)
    reason: str | None
    if letter == "M":
        reason = _m_reason(step.refusal_reason)
    elif step.refusal_reason is not None:
        raise Refusal("letter_law", fold=log.fold)
    else:
        reason = None
    bits: tuple[tuple[str, bool], ...] | None = None
    if letter == "Lambda" or step.up_lift_bits is not None:
        mapping = _bit_map(step.up_lift_bits)
        bits = tuple((name, mapping[name]) for name in UP_LIFT_BITS)
        if letter != "Lambda":
            raise Refusal("up_lift_bit_set", fold=log.fold)
    body = _step_body(letter, before, after, ledger, reason, bits)
    event = FoldEvent(step.action_id, step.predecessor_digest, body)
    kind = log.fold.peek_kind(event)
    if kind == IDEMPOTENT_ACTION_ID or kind == CONFLICTING_ACTION_ID:
        return replace(log, fold=log.fold.apply(event).fold)
    if log.terminal:
        raise Refusal("terminal_absorbing", fold=log.fold)
    if step.predecessor_digest != log.fold.head_digest:
        raise Refusal("HASH_CHAIN_BROKEN", fold=log.fold)
    if not _identical(before, log.metrics):
        raise Refusal("letter_law", fold=log.fold)
    if letter == "Lambda":
        checked_lift_bits(bits)
    _require_letter_law(letter, before, after, ledger)
    applied = log.fold.apply(event)
    if applied.kind != FRESH_ACTION_ID:
        raise Refusal("conflicting_action_id", fold=log.fold)
    return TapeLog(after, applied.fold, log.letters + (letter,), letter == "T")


def replay_tape(
    phi_1: object,
    gamma_2: object,
    residual: object,
    carrier: str,
    steps: Sequence[TapeStep],
) -> TapeLog:
    log = open_tape(phi_1, gamma_2, residual, carrier)
    for step in steps:
        log = append_step(log, step)
    return log

@dataclass(frozen=True)
class LocalClearReceipt:
    """Local discharge receipt. authorized stays false. authorized_by stays None."""

    passedLocally: bool
    holdsJointly: bool
    authorized: bool
    actuallyRan: bool
    holds_on: str = "Terms"
    supplies_terms: str = "Receipt"
    authority_effect: str = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY


def local_clear_receipt() -> LocalClearReceipt:
    """Local bit set. Joint bit unset. authorized stays false."""
    return LocalClearReceipt(
        passedLocally=True,
        holdsJointly=False,
        authorized=False,
        actuallyRan=True,
    )
