"""Hostile probes for the woland_swarm reference engine.

AuthorityEffect: None.
authorized_by: None.

Terms: each test holds_on the pure modules under code/woland_swarm and
supplies_terms a Receipt or a refusal code from that module. No network.
No stand-in objects.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

import pytest

import woland_swarm.machine as machine
from woland_swarm.fold import (
    CONFLICTING_ACTION_ID,
    FRESH_ACTION_ID,
    EventFold,
    FoldEvent,
    Receipt as FoldReceipt,
    Refusal,
    canonical_term as fold_canonical_term,
    chain_digest,
    digest,
    replay,
)
from woland_swarm.ledger import (
    STATE_OUTCOME_UNKNOWN,
    BudgetLedger,
    LedgerError,
    require_bool as ledger_require_bool,
)
from woland_swarm.machine import UP_LIFT_BITS, Refusal as TapeRefusal, checked_lift_bits
from woland_swarm.operad_eis_pciv import TwoSignalDangerGate
from woland_swarm.seats import (
    FiveSeatRun,
    Receipt as SeatReceipt,
    SeatError,
    StimulusProjectionV1,
    Terms,
    require_bool,
    sha256_hex,
)
from woland_swarm.woland_port import (
    CanonicalTerm,
    CanonicalTermError,
    RuntimeRefusalV1,
    canonical_term,
)


def _stimulus(**extra: object) -> dict[str, object]:
    payload: dict[str, object] = {
        "task_id": "task-hostile",
        "objective": "seal the public input",
        "public_input": {"n": 1},
        "answer_schema": {"kind": "int"},
    }
    payload.update(extra)
    return payload


def _terms() -> Terms:
    return Terms(
        term_id="term-hostile",
        version=1,
        holds_on="hostile-terms",
        supplies_terms="hostile-receipt",
    )


def _projected_body() -> dict[str, object]:
    return {
        "task_id": "task-hostile",
        "objective": "seal the public input",
        "public_input": {"n": 1},
        "answer_schema": {"kind": "int"},
        "authority_effect": "None",
    }


def test_forged_receipt_does_not_replace_the_fold_head() -> None:
    fold = EventFold.genesis()
    body = {"kind": "bout", "grade": 1}
    opened = fold.apply(FoldEvent("bout-1", fold.head_digest, body))
    genuine = opened.fold.receipt()
    assert genuine.authorized_by is None
    assert genuine.kind == FRESH_ACTION_ID
    assert genuine.head_digest == chain_digest(fold.head_digest, "bout-1", digest(body))

    forged_body = {"kind": "bout", "grade": 0}
    assert digest(forged_body) != digest(body)
    stolen = chain_digest(fold.head_digest, "bout-1", digest(forged_body))
    assert stolen != genuine.head_digest
    with pytest.raises(Refusal) as spliced:
        fold.apply(FoldEvent("bout-2", "ab" * 32, forged_body))
    assert spliced.value.code == "HASH_CHAIN_BROKEN"

    conflict = opened.fold.apply(FoldEvent("bout-1", genuine.head_digest, forged_body))
    assert conflict.kind == CONFLICTING_ACTION_ID
    assert conflict.fold.head_digest == genuine.head_digest
    issued = conflict.fold.receipt()
    assert issued.head_digest == genuine.head_digest
    assert issued.authorized_by is None
    assert issued.kind == CONFLICTING_ACTION_ID
    replayed = replay((FoldEvent("bout-1", fold.head_digest, body),))
    assert replayed.receipt().head_digest == genuine.head_digest
    planted = FoldReceipt(
        holds_on=genuine.holds_on,
        supplies_terms=genuine.supplies_terms,
        authority_effect="None",
        authorized_by=None,
        head_digest=stolen,
        kind=FRESH_ACTION_ID,
    )
    assert replayed.receipt() != planted
    assert replayed.receipt().head_digest != planted.head_digest

    run = FiveSeatRun(_terms(), _stimulus())
    run.record_outcome("Construct", "left-text")
    run.record_outcome("Discriminate", "right-text")
    seal_digest = run.seal()
    check = run.record_check(
        passed=True,
        coverage_numerator=1,
        coverage_denominator=1,
        residual=0,
    )
    assert check.authorized_by is None
    forged_check = {
        "seat": "Check",
        "passed": True,
        "coverage": "1/1",
        "residual": 0,
        "seal_digest": seal_digest,
        "holds_on": "hostile-terms",
        "authority_effect": "None",
        "authorized_by": True,
    }
    assert sha256_hex(forged_check) != check.digest
    with pytest.raises(SeatError) as seat_forged:
        SeatReceipt(
            seat="Check",
            holds_on="hostile-terms",
            supplies_terms="forged-receipt",
            digest=check.digest,
            authorized_by=True,  # type: ignore[arg-type]
        )
    assert seat_forged.value.code == "AUTHORIZED_BY_NON_NONE"
    with pytest.raises(CanonicalTermError) as term_forged:
        CanonicalTerm(
            kind="int",
            canonical_text='["omega-canonical-v1","int","1"]',
            authorized_by=True,  # type: ignore[arg-type]
        )
    assert term_forged.value.code == "AUTHORITY_EFFECT_FORBIDDEN"
    with pytest.raises(ValueError):
        RuntimeRefusalV1(
            code="ISOLATION_UNAVAILABLE",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail="forged authority bit",
            authorized_by=True,  # type: ignore[arg-type]
        )

    real_digest = sha256_hex(_projected_body())
    with pytest.raises(SeatError) as planted_digest:
        StimulusProjectionV1.project(
            _stimulus(input_sha256="ab" * 32),
            holds_on="hostile-terms",
            supplies_terms="hostile-receipt",
            verify_digest=False,
        )
    assert planted_digest.value.code == "INPUT_SHA256_MISMATCH"
    kept = StimulusProjectionV1.project(
        _stimulus(),
        holds_on="hostile-terms",
        supplies_terms="hostile-receipt",
    )
    assert kept.input_sha256 == real_digest
    assert kept.authorized_by is None


def test_float_inside_a_canonical_term_is_refused() -> None:
    with pytest.raises(CanonicalTermError) as nested:
        canonical_term({"holds_on": "terms", "inner": {"rank": 1.0}})
    assert nested.value.code == "CANONICAL_FLOAT_REFUSED"
    with pytest.raises(CanonicalTermError) as non_finite:
        canonical_term([{"grade": float("nan")}])
    assert non_finite.value.code == "CANONICAL_FLOAT_REFUSED"
    with pytest.raises(CanonicalTermError) as unbounded:
        canonical_term({"price": float("inf")})
    assert unbounded.value.code == "CANONICAL_FLOAT_REFUSED"
    with pytest.raises(Refusal) as folded:
        digest({"outer": {"note": "kept", "price": 0.25}})
    assert folded.value.code == "float_refused"
    with pytest.raises(Refusal) as folded_term:
        fold_canonical_term({"bundle": [{"rank": 1.5}]})
    assert folded_term.value.code == "float_refused"

    term = canonical_term({"grade": Fraction(3, 2), "rank": 1})
    assert term.kind == "mapping"
    assert term.authorized_by is None
    assert term.authority_effect == "None"
    bound = term.receipt_sha256()
    assert len(bound) == 64
    other = canonical_term({"grade": Fraction(3, 2), "rank": 2})
    assert other.receipt_sha256() != bound


def test_zero_and_one_are_refused_where_a_bool_is_required() -> None:
    with pytest.raises(SeatError) as zero_bit:
        require_bool(0, "passed")
    assert zero_bit.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(SeatError) as one_bit:
        require_bool(1, "passed")
    assert one_bit.value.code == "BOOL_TYPE_REQUIRED"
    assert require_bool(False, "passed") is False
    assert require_bool(True, "passed") is True

    with pytest.raises(LedgerError) as ledger_zero:
        ledger_require_bool(0, "count_preflight_as_call")
    assert ledger_zero.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(LedgerError) as ledger_one:
        ledger_require_bool(1, "count_preflight_as_call")
    assert ledger_one.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(LedgerError) as ledger_flag:
        BudgetLedger(
            balance_microusd=10,
            max_cost_microusd=10,
            holds_on="bool-terms",
            supplies_terms="bool-receipt",
            count_preflight_as_call=1,
        )
    assert ledger_flag.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(LedgerError) as ledger_off:
        BudgetLedger(
            balance_microusd=10,
            max_cost_microusd=10,
            holds_on="bool-terms",
            supplies_terms="bool-receipt",
            count_preflight_as_call=0,
        )
    assert ledger_off.value.code == "BOOL_TYPE_REQUIRED"

    gate = TwoSignalDangerGate()
    with pytest.raises(TypeError):
        gate.evaluate(0, 1)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        gate.evaluate(1, 0)  # type: ignore[arg-type]

    ones = tuple((name, 1 if name == "minimality" else True) for name in UP_LIFT_BITS)
    zeros = tuple((name, 0 if name == "preservation" else True) for name in UP_LIFT_BITS)
    with pytest.raises(TapeRefusal) as one_lift:
        checked_lift_bits(ones)
    assert one_lift.value.code == "up_lift_bit_not_bool"
    with pytest.raises(TapeRefusal) as zero_lift:
        checked_lift_bits(zeros)
    assert zero_lift.value.code == "up_lift_bit_not_bool"

    with pytest.raises(SeatError) as verify_zero:
        StimulusProjectionV1.project(
            _stimulus(),
            holds_on="hostile-terms",
            supplies_terms="hostile-receipt",
            verify_digest=0,
        )
    assert verify_zero.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(SeatError) as verify_one:
        StimulusProjectionV1.project(
            _stimulus(),
            holds_on="hostile-terms",
            supplies_terms="hostile-receipt",
            verify_digest=1,
        )
    assert verify_one.value.code == "BOOL_TYPE_REQUIRED"

    run = FiveSeatRun(_terms(), _stimulus())
    run.record_outcome("Construct", "left-text")
    run.record_outcome("Discriminate", "right-text")
    run.seal()
    with pytest.raises(SeatError) as passed_one:
        run.record_check(passed=1, coverage_numerator=1, coverage_denominator=1, residual=0)
    assert passed_one.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(SeatError) as passed_zero:
        run.record_check(passed=0, coverage_numerator=1, coverage_denominator=1, residual=0)
    assert passed_zero.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(SeatError) as stop_one:
        run.integrate(stop=1)
    assert stop_one.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(SeatError) as stop_zero:
        run.integrate(stop=0)
    assert stop_zero.value.code == "BOOL_TYPE_REQUIRED"


def test_outcome_unknown_does_not_refund() -> None:
    ledger = BudgetLedger(
        balance_microusd=100,
        max_cost_microusd=80,
        holds_on="unknown-terms",
        supplies_terms="unknown-receipt",
    )
    reserved = ledger.reserve_round_slots(1, microusd=30, action_id="unknown-hold")
    unknown = ledger.mark_outcome_unknown(reserved["reservation_id"])
    assert unknown["state"] == STATE_OUTCOME_UNKNOWN
    assert unknown["spent_microusd"] == 0
    assert unknown["authorized_by"] is None
    assert unknown["record_kind"] == "Receipt"
    assert ledger.held_microusd == 30
    assert ledger.spent_microusd == 0
    assert ledger.model_calls == 6
    with pytest.raises(LedgerError) as refunded:
        ledger.refund(reserved["reservation_id"])
    assert refunded.value.code == "OUTCOME_UNKNOWN_NO_REFUND"
    assert ledger.held_microusd == 30
    assert ledger.spent_microusd == 0
    assert ledger.model_calls == 6
    again = ledger.mark_outcome_unknown(reserved["reservation_id"])
    assert again["state"] == STATE_OUTCOME_UNKNOWN
    assert again["held_microusd"] == 30
    assert ledger.held_microusd == 30
    assert ledger.spent_microusd == 0
    current = ledger.receipt(reserved["reservation_id"])
    assert current["state"] == STATE_OUTCOME_UNKNOWN
    assert current["supplies_terms"] == STATE_OUTCOME_UNKNOWN
    assert current["authorized_by"] is None


def test_signal_two_alone_is_not_defensive_lockdown() -> None:
    gate = TwoSignalDangerGate()
    for severity in (None, "LOW", "MEDIUM", "HIGH", "CRITICAL"):
        alone = gate.evaluate(False, True, severity=severity)
        assert alone.code == "TWO_SIGNAL_COLLAPSE"
        assert alone.decision == "TWO_SIGNAL_COLLAPSE"
        assert alone.decision != "DEFENSIVE_LOCKDOWN"
        assert alone.both_signals_path is False
        assert alone.authorized_by is None
        assert alone.authority_effect is None
    hosted = gate.evaluate(False, True, severity="LOW", observer_id="HOST")
    assert hosted.code == "TWO_SIGNAL_COLLAPSE"
    assert hosted.decision != "DEFENSIVE_LOCKDOWN"
    assert hosted.both_signals_path is False
    derived = gate.evaluate(False, True, severity="CRITICAL", observer_id="MODEL")
    assert derived.code == "TWO_SIGNAL_COLLAPSE"
    assert derived.decision != "QUARANTINED"
    assert derived.both_signals_path is False
    both = gate.evaluate(True, True, severity="LOW", observer_id="HOST")
    assert both.code == "BOTH_SIGNALS"
    assert both.decision == "DEFENSIVE_LOCKDOWN"
    assert both.both_signals_path is True
    repeat = gate.evaluate(False, True, severity="LOW", observer_id="HOST")
    assert repeat.decision != both.decision
    assert repeat.both_signals_path is False


def test_hidden_key_synonym_is_refused() -> None:
    holds_on = "projection-terms"
    supplies_terms = "projection-receipt"
    with pytest.raises(SeatError) as hyphenated:
        StimulusProjectionV1.project(
            _stimulus(**{"Ground-Truth": "sealed"}),
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )
    assert hyphenated.value.code == "HIDDEN_KEY_SYNONYM"
    nested = _stimulus()
    nested["public_input"] = {"n": 1, "oracle-answer": "sealed"}
    with pytest.raises(SeatError) as nested_synonym:
        StimulusProjectionV1.project(
            nested,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )
    assert nested_synonym.value.code == "HIDDEN_KEY_SYNONYM"
    prefixed = _stimulus()
    prefixed["answer_schema"] = {"kind": "int", "expected_label": "sealed"}
    with pytest.raises(SeatError) as prefix_synonym:
        StimulusProjectionV1.project(
            prefixed,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )
    assert prefix_synonym.value.code == "HIDDEN_KEY_SYNONYM"
    camel = _stimulus()
    camel["public_input"] = {"n": 1, "heldOutTerms": "sealed"}
    with pytest.raises(SeatError) as camel_synonym:
        StimulusProjectionV1.project(
            camel,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )
    assert camel_synonym.value.code == "HIDDEN_KEY_SYNONYM"


def test_passed_locally_does_not_set_authorized() -> None:
    bind = getattr(machine, "local_clear_receipt")
    receipt = bind()
    assert getattr(receipt, "passedLocally") is True
    assert getattr(receipt, "holdsJointly") is False
    assert getattr(receipt, "authorized") is False
    assert getattr(receipt, "actuallyRan") is True
    assert getattr(receipt, "authorized_by") is None
