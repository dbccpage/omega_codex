"""Replayable event fold and predecessor-digest chain.

AuthorityEffect: None.
authorized_by: None.

Terms: a fold holds_on predecessor digests and action ids.
It supplies_terms a Receipt. The head is the replay of the applied events.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Mapping, Sequence

AUTHORITY_EFFECT = "None"
AUTHORIZED_BY = None

FRESH_ACTION_ID = "fresh_action_id"
IDEMPOTENT_ACTION_ID = "idempotent_action_id"
CONFLICTING_ACTION_ID = "conflicting_action_id"

EXACT_FIELDS = frozenset(
    {
        "b",
        "d",
        "gamma_2",
        "grade",
        "phi_1",
        "price",
        "rank",
        "residual",
        "s",
        "s_next",
    }
)

_HEX = frozenset("0123456789abcdef")


class Refusal(Exception):
    def __init__(
        self,
        code: str,
        *,
        fold: EventFold | None = None,
        type_name: str | None = None,
    ) -> None:
        self.code = code
        self.fold = fold
        self.type_name = type_name
        super().__init__(code)


def exact_quantity(value: object, field_name: str = "quantity") -> int | Fraction:
    """Accept only int or fractions.Fraction. Reject float and bool."""
    del field_name
    if type(value) is bool:
        raise Refusal("bool_used_as_number")
    if isinstance(value, float):
        raise Refusal("float_refused")
    if type(value) is int:
        return value
    if type(value) is Fraction:
        if value.denominator == 1:
            return value.numerator
        return value
    raise Refusal("quantity_type_refused", type_name=type(value).__name__)


def _wire_quantity(value: int | Fraction) -> int | list[object]:
    if type(value) is int:
        return value
    if type(value) is Fraction:
        return ["Q", value.numerator, value.denominator]
    raise Refusal("quantity_type_refused", type_name=type(value).__name__)


def canonical_term(value: object) -> object:
    """JSON-ready term. Unknown objects are refused instead of coerced."""
    if value is None or type(value) is bool or type(value) is int or type(value) is str:
        return value
    if isinstance(value, float):
        raise Refusal("float_refused")
    if type(value) is Fraction:
        return _wire_quantity(exact_quantity(value, "quantity"))
    if type(value) is list or type(value) is tuple:
        return [canonical_term(item) for item in value]
    if type(value) is set or type(value) is frozenset:
        wired = [canonical_term(item) for item in value]
        wired.sort(
            key=lambda item: json.dumps(
                item,
                sort_keys=True,
                separators=(",", ":"),
                ensure_ascii=False,
                allow_nan=False,
            )
        )
        return ["set", wired]
    if type(value) is dict:
        out: dict[str, object] = {}
        for key, item in value.items():
            if type(key) is not str:
                raise Refusal("digest_unknown_type", type_name=type(key).__name__)
            if key in EXACT_FIELDS:
                out[key] = _wire_quantity(exact_quantity(item, key))
            else:
                out[key] = canonical_term(item)
        return out
    raise Refusal("digest_unknown_type", type_name=type(value).__name__)


def digest(value: object) -> str:
    """SHA-256 of a canonical term. Unknown objects are refused, not stringified."""
    wired = canonical_term(value)
    try:
        encoded = json.dumps(
            wired,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=False,
            allow_nan=False,
        )
    except (TypeError, ValueError) as exc:
        raise Refusal("digest_unknown_type") from exc
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


_GENESIS_BODY = {"kind": "genesis", "schema": "woland_swarm.fold.v1"}
GENESIS_DIGEST = digest(_GENESIS_BODY)


def _action_id(value: object) -> str:
    if type(value) is not str or value == "":
        raise Refusal("action_id", type_name=None if type(value) is str else type(value).__name__)
    return value


def _hex64(value: object) -> str:
    if type(value) is not str or len(value) != 64:
        raise Refusal("HASH_CHAIN_BROKEN")
    for char in value:
        if char not in _HEX:
            raise Refusal("HASH_CHAIN_BROKEN")
    return value


def classify_action_id(prior: Mapping[str, str], action_id: str, body_digest: str) -> str:
    """Split a repeated action id into idempotent or conflicting."""
    name = _action_id(action_id)
    if type(body_digest) is not str:
        raise Refusal("digest_unknown_type", type_name=type(body_digest).__name__)
    if name not in prior:
        return FRESH_ACTION_ID
    if prior[name] == body_digest:
        return IDEMPOTENT_ACTION_ID
    return CONFLICTING_ACTION_ID


def chain_digest(predecessor: str, action_id: str, body_digest: str) -> str:
    return digest(
        {
            "action_id": action_id,
            "body_digest": body_digest,
            "predecessor_digest": predecessor,
        }
    )


@dataclass(frozen=True, slots=True)
class FoldEvent:
    action_id: str
    predecessor_digest: str
    body: object


@dataclass(frozen=True, slots=True)
class Receipt:
    holds_on: tuple[str, ...]
    supplies_terms: tuple[str, ...]
    authority_effect: str
    authorized_by: None
    head_digest: str
    kind: str


@dataclass(frozen=True, slots=True)
class Applied:
    fold: EventFold
    kind: str


_HOLDS_ON = ("Terms", "predecessor_digest", "action_id")
_SUPPLIES = ("Receipt", "head_digest", "idempotent_action_id", "conflicting_action_id")


@dataclass(frozen=True, slots=True)
class EventFold:
    head_digest: str
    results_by_action_id: tuple[tuple[str, str], ...]
    idempotent_action_ids: tuple[str, ...]
    conflicting_action_ids: tuple[tuple[str, str, str], ...]
    authority_effect: str = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY
    holds_on: tuple[str, ...] = _HOLDS_ON
    supplies_terms: tuple[str, ...] = _SUPPLIES

    @staticmethod
    def genesis(
        *,
        holds_on: tuple[str, ...] = _HOLDS_ON,
        supplies_terms: tuple[str, ...] = _SUPPLIES,
    ) -> EventFold:
        return EventFold(
            head_digest=GENESIS_DIGEST,
            results_by_action_id=(),
            idempotent_action_ids=(),
            conflicting_action_ids=(),
            authority_effect=AUTHORITY_EFFECT,
            authorized_by=AUTHORIZED_BY,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )

    def receipt(self) -> Receipt:
        if self.conflicting_action_ids:
            kind = CONFLICTING_ACTION_ID
        elif self.idempotent_action_ids:
            kind = IDEMPOTENT_ACTION_ID
        else:
            kind = FRESH_ACTION_ID
        return Receipt(
            holds_on=self.holds_on,
            supplies_terms=self.supplies_terms,
            authority_effect=AUTHORITY_EFFECT,
            authorized_by=AUTHORIZED_BY,
            head_digest=self.head_digest,
            kind=kind,
        )

    def peek_kind(self, event: FoldEvent) -> str:
        action_id = _action_id(event.action_id)
        body_digest = digest(event.body)
        return classify_action_id(dict(self.results_by_action_id), action_id, body_digest)

    def apply(self, event: FoldEvent) -> Applied:
        if self.authority_effect != AUTHORITY_EFFECT or self.authorized_by is not None:
            raise Refusal("authority_effect", fold=self)
        action_id = _action_id(event.action_id)
        body_digest = digest(event.body)
        kind = classify_action_id(dict(self.results_by_action_id), action_id, body_digest)
        if kind == IDEMPOTENT_ACTION_ID:
            nxt = replace(
                self,
                idempotent_action_ids=self.idempotent_action_ids + (action_id,),
                authority_effect=AUTHORITY_EFFECT,
                authorized_by=AUTHORIZED_BY,
            )
            return Applied(nxt, kind)
        if kind == CONFLICTING_ACTION_ID:
            kept = dict(self.results_by_action_id)[action_id]
            row = (action_id, kept, body_digest)
            nxt = replace(
                self,
                conflicting_action_ids=self.conflicting_action_ids + (row,),
                authority_effect=AUTHORITY_EFFECT,
                authorized_by=AUTHORIZED_BY,
            )
            return Applied(nxt, kind)
        predecessor = _hex64(event.predecessor_digest)
        if predecessor != self.head_digest:
            raise Refusal("HASH_CHAIN_BROKEN", fold=self)
        head = chain_digest(predecessor, action_id, body_digest)
        nxt = replace(
            self,
            head_digest=head,
            results_by_action_id=self.results_by_action_id + ((action_id, body_digest),),
            authority_effect=AUTHORITY_EFFECT,
            authorized_by=AUTHORIZED_BY,
        )
        return Applied(nxt, kind)


def replay(events: Sequence[FoldEvent], base: EventFold | None = None) -> EventFold:
    """Fold events from the genesis head, or from base, in order."""
    state = EventFold.genesis() if base is None else base
    for event in events:
        state = state.apply(event).fold
    return state
