"""Three-state budget ledger for woland_swarm.

AuthorityEffect: None.
authorized_by: None.

Terms: a ledger `holds_on` the caller-supplied term id and `supplies_terms`
the reservation state on each `Receipt`.

What this supports: `PreflightRefused` records integer spend 0 and does not
increment model calls; `OutcomeUnknown` keeps the reservation and does not
refund; `Settled` records the final integer spend; a round count `R >= 1`
reserves `2R+4` slots as integers.

What this does not support: a wire send, a provider price feed, or a
non-None `authorized_by`.

Narrowest claim: on these terms, the three recorded outcomes are
`PreflightRefused`, `OutcomeUnknown`, and `Settled`.

Next test: drive each outcome with a scripted quote and read `model_calls`,
`spent_microusd`, and `held_microusd`.
"""

from __future__ import annotations

from typing import Mapping

AUTHORITY_EFFECT: str = "None"
AUTHORIZED_BY: None = None

STATE_RESERVED: str = "Reserved"
STATE_PREFLIGHT_REFUSED: str = "PreflightRefused"
STATE_OUTCOME_UNKNOWN: str = "OutcomeUnknown"
STATE_SETTLED: str = "Settled"

_RECEIPT_KIND: str = "Receipt"


class LedgerError(ValueError):
    """Fail-closed ledger refusal with a code."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def require_bool(value: object, name: str) -> bool:
    """Accept only `bool`. Reject `0` and `1` because `type(0) is bool` is false."""
    if type(value) is not bool:
        raise LedgerError(
            "BOOL_TYPE_REQUIRED",
            f"{name} requires bool, got {type(value).__name__}",
        )
    return value


def require_int(value: object, name: str) -> int:
    """Accept only `int`. `bool` is not an int here."""
    if type(value) is not int:
        raise LedgerError(
            "INT_TYPE_REQUIRED",
            f"{name} requires int, got {type(value).__name__}",
        )
    return value


def schedule_slots(rounds: int) -> dict[str, int]:
    """Integer parts of a `2R+4` slot reservation.

    Two proposer slots, two initial falsifier slots, `R` integration slots,
    `R-1` intermediate falsifier slots, and one final falsifier slot.
    """
    rounds = require_int(rounds, "rounds")
    if rounds < 1:
        raise LedgerError("ROUNDS_BELOW_ONE", "rounds must be an int >= 1")
    proposer_slots = 2
    initial_falsifier_slots = 2
    integration_slots = rounds
    intermediate_falsifier_slots = rounds - 1
    final_falsifier_slots = 1
    slots = proposer_slots + initial_falsifier_slots + integration_slots
    slots += intermediate_falsifier_slots + final_falsifier_slots
    linear = 2 * rounds + 4
    if slots != linear:
        raise LedgerError("SLOT_SUM_MISMATCH", f"{slots} != {linear}")
    return {
        "rounds": rounds,
        "slots": slots,
        "proposer_slots": proposer_slots,
        "initial_falsifier_slots": initial_falsifier_slots,
        "integration_slots": integration_slots,
        "intermediate_falsifier_slots": intermediate_falsifier_slots,
        "final_falsifier_slots": final_falsifier_slots,
    }


class BudgetLedger:
    """Reservation ledger with three recorded outcomes.

    `max_cost_microusd == 0` disables paid dispatch. A positive quote in that
    case is `PreflightRefused` with spend 0 and no model-call increment.
    Post-dispatch unknown usage stays `OutcomeUnknown` until `settle`.
    """

    def __init__(
        self,
        *,
        balance_microusd: object,
        max_cost_microusd: object,
        holds_on: str,
        supplies_terms: str,
        count_preflight_as_call: object = False,
    ) -> None:
        balance = require_int(balance_microusd, "balance_microusd")
        cap = require_int(max_cost_microusd, "max_cost_microusd")
        if type(holds_on) is not str or not holds_on:
            raise LedgerError("TERMS_REQUIRED", "holds_on must be a non-empty str")
        if type(supplies_terms) is not str or not supplies_terms:
            raise LedgerError("TERMS_REQUIRED", "supplies_terms must be a non-empty str")
        if balance < 0 or cap < 0:
            raise LedgerError("NEGATIVE_BUDGET", "balance and max cost must be >= 0")
        counted = require_bool(count_preflight_as_call, "count_preflight_as_call")
        if counted:
            raise LedgerError(
                "PREFLIGHT_CALL_COUNT_REFUSED",
                "PreflightRefused does not increment model calls",
            )
        self.holds_on = holds_on
        self.supplies_terms = supplies_terms
        self.authority_effect = AUTHORITY_EFFECT
        self.authorized_by = AUTHORIZED_BY
        self._balance_microusd = balance
        self.max_cost_microusd = cap
        self.spent_microusd = 0
        self.held_microusd = 0
        self.held_slots = 0
        self.spent_slots = 0
        self.model_calls = 0
        self._next_id = 1
        self._rows: dict[int, dict[str, object]] = {}
        self._by_action: dict[str, int] = {}

    def available_microusd(self) -> int:
        return self._balance_microusd - self.spent_microusd - self.held_microusd

    def reserve_round_slots(
        self,
        rounds: object,
        *,
        microusd: object,
        action_id: str,
    ) -> dict[str, object]:
        """Hold a `2R+4` slot reservation, or record `PreflightRefused`."""
        if type(action_id) is not str or not action_id:
            raise LedgerError("ACTION_ID_REQUIRED", "action_id must be a non-empty str")
        parts = schedule_slots(require_int(rounds, "rounds"))
        quote = require_int(microusd, "microusd")
        if quote < 0:
            raise LedgerError("NEGATIVE_QUOTE", "microusd must be >= 0")
        prior = self._by_action.get(action_id)
        if prior is not None:
            return self._idempotent(prior, parts, quote)
        if self._paid_quote_refused(quote):
            return self._record_preflight(parts, quote, action_id, "PAID_DISPATCH_OFF")
        if quote > self.available_microusd():
            return self._record_preflight(parts, quote, action_id, "QUOTE_EXCEEDS_AVAILABLE")
        if self.spent_microusd + self.held_microusd + quote > self.max_cost_microusd:
            return self._record_preflight(parts, quote, action_id, "QUOTE_EXCEEDS_MAX_COST")
        row = self._new_row(parts, quote, action_id, STATE_RESERVED)
        row["held_microusd"] = quote
        row["released_microusd"] = 0
        row["model_calls_delta"] = 0
        self.held_microusd += quote
        self.held_slots += parts["slots"]
        return self._public(row)

    def preflight_refuse(self, reservation_id: object) -> dict[str, object]:
        """Release a pre-dispatch hold. Spend 0. Do not increment model calls."""
        row = self._live(reservation_id)
        if row["state"] == STATE_PREFLIGHT_REFUSED:
            return self._public(row)
        if row["state"] != STATE_RESERVED:
            raise LedgerError(
                "PREFLIGHT_NOT_RESERVED",
                f"state {row['state']} cannot move to PreflightRefused",
            )
        quote = row["reserved_microusd"]
        slots = row["slots"]
        if type(quote) is not int or type(slots) is not int:
            raise LedgerError("ROW_NOT_INT", "reservation amounts must stay int")
        self.held_microusd -= quote
        self.held_slots -= slots
        row["state"] = STATE_PREFLIGHT_REFUSED
        row["spent_microusd"] = 0
        row["held_microusd"] = 0
        row["released_microusd"] = quote
        row["model_calls_delta"] = 0
        row["supplies_terms"] = STATE_PREFLIGHT_REFUSED
        return self._public(row)

    def mark_outcome_unknown(self, reservation_id: object) -> dict[str, object]:
        """Post-dispatch hold. The reservation stays. There is no refund."""
        row = self._live(reservation_id)
        if row["state"] == STATE_OUTCOME_UNKNOWN:
            return self._public(row)
        if row["state"] != STATE_RESERVED:
            raise LedgerError(
                "UNKNOWN_NOT_RESERVED",
                f"state {row['state']} cannot move to OutcomeUnknown",
            )
        slots = row["slots"]
        if type(slots) is not int:
            raise LedgerError("ROW_NOT_INT", "slots must stay int")
        self.model_calls += slots
        row["state"] = STATE_OUTCOME_UNKNOWN
        row["model_calls_delta"] = slots
        row["supplies_terms"] = STATE_OUTCOME_UNKNOWN
        return self._public(row)

    def settle(self, reservation_id: object, spent_microusd: object) -> dict[str, object]:
        """Record the final integer spend and release only the known remainder."""
        spent = require_int(spent_microusd, "spent_microusd")
        if spent < 0:
            raise LedgerError("NEGATIVE_SPEND", "spent_microusd must be >= 0")
        row = self._live(reservation_id)
        reserved = row["reserved_microusd"]
        slots = row["slots"]
        if type(reserved) is not int or type(slots) is not int:
            raise LedgerError("ROW_NOT_INT", "reservation amounts must stay int")
        if spent > reserved:
            raise LedgerError("SPEND_ABOVE_RESERVATION", "spend exceeds the reserved int")
        state = row["state"]
        if state == STATE_SETTLED:
            if row["spent_microusd"] != spent:
                raise LedgerError("SETTLE_CONFLICT", "this action already settled another int")
            return self._public(row)
        if state == STATE_PREFLIGHT_REFUSED:
            raise LedgerError("SETTLE_AFTER_PREFLIGHT", "PreflightRefused has spend 0")
        if state == STATE_RESERVED:
            self.model_calls += slots
            row["model_calls_delta"] = slots
            self.held_microusd -= reserved
            self.held_slots -= slots
        elif state == STATE_OUTCOME_UNKNOWN:
            self.held_microusd -= reserved
            self.held_slots -= slots
        else:
            raise LedgerError("SETTLE_STATE", f"state {state} cannot settle")
        self.spent_microusd += spent
        self.spent_slots += slots
        row["state"] = STATE_SETTLED
        row["spent_microusd"] = spent
        row["held_microusd"] = 0
        row["released_microusd"] = reserved - spent
        row["supplies_terms"] = STATE_SETTLED
        return self._public(row)

    def refund(self, reservation_id: object) -> dict[str, object]:
        """Refuse to refund `OutcomeUnknown`. Pre-dispatch release is `preflight_refuse`."""
        row = self._live(reservation_id)
        state = row["state"]
        if state == STATE_OUTCOME_UNKNOWN:
            raise LedgerError(
                "OUTCOME_UNKNOWN_NO_REFUND",
                "OutcomeUnknown keeps the reservation",
            )
        if state == STATE_RESERVED:
            raise LedgerError(
                "USE_PREFLIGHT_REFUSED",
                "a pre-dispatch release is PreflightRefused",
            )
        raise LedgerError("REFUND_REFUSED", f"state {state} has no refund path")

    def receipt(self, reservation_id: object) -> dict[str, object]:
        row = self._live(reservation_id)
        return self._public(row)

    def _paid_quote_refused(self, quote: int) -> bool:
        return quote > 0 and self.max_cost_microusd == 0

    def _record_preflight(
        self,
        parts: Mapping[str, int],
        quote: int,
        action_id: str,
        reason: str,
    ) -> dict[str, object]:
        row = self._new_row(parts, quote, action_id, STATE_PREFLIGHT_REFUSED)
        row["spent_microusd"] = 0
        row["held_microusd"] = 0
        row["released_microusd"] = 0
        row["model_calls_delta"] = 0
        row["refusal_reason"] = reason
        return self._public(row)

    def _new_row(
        self,
        parts: Mapping[str, int],
        quote: int,
        action_id: str,
        state: str,
    ) -> dict[str, object]:
        reservation_id = self._next_id
        self._next_id += 1
        row: dict[str, object] = {
            "record_kind": _RECEIPT_KIND,
            "reservation_id": reservation_id,
            "action_id": action_id,
            "state": state,
            "holds_on": self.holds_on,
            "supplies_terms": state,
            "authority_effect": AUTHORITY_EFFECT,
            "authorized_by": AUTHORIZED_BY,
            "quoted_microusd": quote,
            "reserved_microusd": quote if state == STATE_RESERVED else 0,
            "spent_microusd": 0,
            "held_microusd": 0,
            "released_microusd": 0,
            "model_calls_delta": 0,
            "rounds": parts["rounds"],
            "slots": parts["slots"],
            "proposer_slots": parts["proposer_slots"],
            "initial_falsifier_slots": parts["initial_falsifier_slots"],
            "integration_slots": parts["integration_slots"],
            "intermediate_falsifier_slots": parts["intermediate_falsifier_slots"],
            "final_falsifier_slots": parts["final_falsifier_slots"],
        }
        self._rows[reservation_id] = row
        self._by_action[action_id] = reservation_id
        return row

    def _idempotent(
        self,
        reservation_id: int,
        parts: Mapping[str, int],
        quote: int,
    ) -> dict[str, object]:
        row = self._rows[reservation_id]
        same = row["quoted_microusd"] == quote and row["rounds"] == parts["rounds"]
        same = same and row["slots"] == parts["slots"]
        if not same:
            raise LedgerError(
                "ACTION_ID_CONFLICT",
                "this action_id already reserved a different int quote",
            )
        return self._public(row)

    def _live(self, reservation_id: object) -> dict[str, object]:
        ident = require_int(reservation_id, "reservation_id")
        row = self._rows.get(ident)
        if row is None:
            raise LedgerError("UNKNOWN_RESERVATION", f"reservation {ident} is not on this ledger")
        return row

    def _public(self, row: Mapping[str, object]) -> dict[str, object]:
        return dict(row)
