"""Reference-engine checks for woland_swarm.

AuthorityEffect: None.
authorized_by: None.

Terms: each test holds_on the pure modules under code/woland_swarm and
supplies_terms a Receipt, a refusal code, or an integer grade from that
module. No network. No stand-in objects.
"""

from __future__ import annotations

import os
import sys
from dataclasses import fields
from fractions import Fraction
from pathlib import Path

_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

import pytest

from woland_swarm.checkers import (
    consecutive_coboundary_is_zero,
    matrix_rank,
    rank_qd_equals_rank_d,
    run_declared_controls as run_checker_controls,
    three_bit_obstruction,
    three_bit_positive_control,
    triangle_coboundary_pair,
    triangle_coboundary_receipt,
    visibility_gap_example,
    visibility_match_example,
)
from woland_swarm.fold import (
    CONFLICTING_ACTION_ID,
    FRESH_ACTION_ID,
    EventFold,
    FoldEvent,
    Refusal,
    digest,
    exact_quantity,
)
from woland_swarm.ledger import (
    STATE_OUTCOME_UNKNOWN,
    STATE_PREFLIGHT_REFUSED,
    STATE_SETTLED,
    BudgetLedger,
    LedgerError,
    schedule_slots,
)
from woland_swarm.machine import (
    CLOSED_TAPE,
    UP_LIFT_BITS,
    DemandEvent,
    DemandRegister,
    TapeStep,
    append_step,
    checked_lift_bits,
    demand_account,
    metrics,
    normalize_letter,
    open_tape,
    replay_demands,
    s_next,
    screen_change,
)
from woland_swarm.operad_eis_pciv import (
    FdpRefusal,
    PromptGenomeV1,
    ProtectedSpanV1,
    TregSupervisor,
    TwoSignalDangerGate,
    apply_prompt_mutation,
    create_prompt_genome,
    hill_response,
    require_hill_coefficient,
    run_declared_controls as run_operad_controls,
)
from woland_swarm.seats import (
    AUTHORITY_EFFECT,
    FiveSeatRun,
    SeatError,
    StimulusProjectionV1,
    Terms,
    require_bool,
    require_int,
    sha256_hex,
)
from woland_swarm.woland_port import (
    AUTHORIZED_BY,
    WOLAND_ANCESTOR,
    WOLAND_BASE_SPECIALIZATION_V1,
    WINDOWS_ISOLATION_REFUSAL,
    POSIX_ISOLATION_REFUSAL,
    BudgetDefaultsV1,
    CanonicalTermError,
    PortName,
    RoutingTerminal,
    SandboxHostResult,
    SpecializationError,
    canonical_term,
    offline_seam,
    require_exact_int,
    sandbox_result,
    specialize,
)


def _lift_bits(**overrides: bool) -> tuple[tuple[str, bool], ...]:
    return tuple((name, overrides.get(name, True)) for name in UP_LIFT_BITS)


def _stimulus(**extra: object) -> dict[str, object]:
    payload: dict[str, object] = {
        "task_id": "task-1",
        "objective": "seal the public input",
        "public_input": {"n": 1},
        "answer_schema": {"kind": "int"},
    }
    payload.update(extra)
    return payload


def _terms(term_id: str = "term-1") -> Terms:
    return Terms(
        term_id=term_id,
        version=1,
        holds_on="reference-engine-terms",
        supplies_terms="reference-engine-receipt",
    )


def _append(log, action_id: str, letter: str, after, **kwargs):
    step = TapeStep(
        action_id=action_id,
        letter=letter,
        before=log.metrics,
        after=after,
        predecessor_digest=log.fold.head_digest,
        **kwargs,
    )
    return append_step(log, step), step


def test_demand_step_uses_s_minus_d_plus_b() -> None:
    stock = s_next(5, 2, 1)
    assert type(stock) is int and stock == 4
    rational = s_next(Fraction(5, 2), Fraction(1, 2), Fraction(1, 2))
    assert type(rational) is Fraction and rational == Fraction(5, 2)

    account = demand_account(("a", "b", "c"), ("b",), ("d",))
    assert account.s == 3 and account.d == 1 and account.b == 1
    assert account.s_next == 3
    assert account.nxt == frozenset({"a", "c", "d"})
    assert account.remaining == frozenset({"a", "c"})

    weights = {"a": Fraction(1, 3), "b": Fraction(2, 3), "c": 4}
    register = DemandRegister.open(("a", "b"), weights)
    assert type(register.stock) is int and register.stock == 1
    updated, weighted = register.apply(("a",), ("c",), weights)
    assert weighted.s == register.stock
    assert type(weighted.s_next) is Fraction and weighted.s_next == Fraction(14, 3)
    assert updated.stock == Fraction(14, 3)
    assert updated.items == frozenset({"b", "c"})

    with pytest.raises(Refusal) as overlap:
        demand_account(("a",), (), ("a",))
    assert overlap.value.code == "birth_meets_remaining"

    opened = DemandRegister.open(("a", "b"))
    fold, current = replay_demands(
        opened,
        (
            DemandEvent("demand-1", ("a",), ("c",)),
            DemandEvent("demand-1", ("b",), ("d",)),
        ),
    )
    assert current.items == frozenset({"b", "c"})
    assert current.stock == 2
    assert fold.conflicting_action_ids[0][0] == "demand-1"
    assert fold.receipt().kind == CONFLICTING_ACTION_ID
    assert fold.authorized_by is None
    assert "Receipt" in fold.supplies_terms
    assert "s_next" in fold.holds_on


def test_xrx_change_is_refused() -> None:
    assert screen_change("identify") == "identify"
    assert screen_change("remove_assertion") == "remove_assertion"
    assert screen_change("add_term") == "add_term"
    assert screen_change("add_assertion") == "add_assertion"
    assert screen_change("") == ""

    with pytest.raises(Refusal) as named:
        screen_change("xrx")
    assert named.value.code == "xrx"
    with pytest.raises(Refusal) as aliased:
        screen_change("add_xrx")
    assert aliased.value.code == "xrx"
    with pytest.raises(Refusal) as unknown:
        screen_change("widen")
    assert unknown.value.code == "unknown_change"
    with pytest.raises(Refusal) as typed:
        screen_change(1)  # type: ignore[arg-type]
    assert typed.value.code == "unknown_change"


def test_eight_letter_tape_reaches_terminal_t() -> None:
    assert len(CLOSED_TAPE) == 8
    assert CLOSED_TAPE == frozenset({"E", "R", "C", "I", "Lambda", "D", "M", "T"})
    assert normalize_letter("Λ") == "Lambda"
    assert normalize_letter("Lambda") == "Lambda"
    with pytest.raises(Refusal) as closed:
        normalize_letter("CP")
    assert closed.value.code == "closed_alphabet"

    blocked = open_tape(1, 1, 0, "c0")
    with pytest.raises(Refusal) as open_obstruction:
        _append(blocked, "e-blocked", "E", metrics(0, 0, 0, "c0"))
    assert open_obstruction.value.code == "REFUSED_OPEN_OBSTRUCTION"

    log = open_tape(2, 0, 1, "c0")
    log, _step_r = _append(log, "letter-r", "R", metrics(2, 0, 4, "c0"))
    log, _step_c = _append(log, "letter-c", "C", metrics(2, 0, 0, "c1"))
    log, step_i = _append(log, "letter-i", "I", metrics(2, 0, 0, "c1"))
    repeat = append_step(log, step_i)
    assert repeat.letters == log.letters
    assert repeat.metrics == log.metrics
    assert "letter-i" in repeat.fold.idempotent_action_ids
    conflicted = append_step(
        log,
        TapeStep(
            action_id="letter-i",
            letter="I",
            before=step_i.before,
            after=metrics(2, 0, 1, "c1"),
            predecessor_digest=step_i.predecessor_digest,
        ),
    )
    assert conflicted.metrics == log.metrics
    assert conflicted.letters == log.letters
    assert conflicted.fold.conflicting_action_ids

    with pytest.raises(Refusal) as broken:
        append_step(
            log,
            TapeStep(
                action_id="stale-head",
                letter="I",
                before=log.metrics,
                after=log.metrics,
                predecessor_digest="ab" * 32,
            ),
        )
    assert broken.value.code == "HASH_CHAIN_BROKEN"

    log = repeat
    log, _step_l = _append(
        log,
        "letter-lambda",
        "Lambda",
        metrics(2, 0, 0, "c2"),
        up_lift_bits=_lift_bits(),
    )
    log, _step_d = _append(
        log,
        "letter-d",
        "D",
        metrics(0, 0, 0, "c2"),
        loss_ledger=("phi-drop",),
    )
    log, _step_e = _append(log, "letter-e", "E", metrics(0, 0, 0, "c2"))
    log, _step_m = _append(
        log,
        "letter-m",
        "M",
        metrics(0, 0, 0, "c2"),
        refusal_reason="REFUSED_DETECTOR_INADEQUATE",
    )
    log, _step_t = _append(log, "letter-t", "T", metrics(0, 0, 0, "c2"))
    assert log.letters == ("R", "C", "I", "Lambda", "D", "E", "M", "T")
    assert set(log.letters) == set(CLOSED_TAPE)
    assert log.terminal is True
    assert log.receipt().authorized_by is None
    assert "Receipt" in log.receipt().supplies_terms
    with pytest.raises(Refusal) as absorbing:
        _append(log, "after-t", "I", log.metrics)
    assert absorbing.value.code == "terminal_absorbing"

    kept = open_tape(2, 0, 1, "same")
    with pytest.raises(Refusal) as nonzero_e:
        _append(kept, "e-keep", "E", metrics(2, 0, 1, "same"))
    assert nonzero_e.value.code == "letter_law"
    cleared, _erased = _append(kept, "letter-e-clear", "E", metrics(0, 0, 0, "same"))
    assert cleared.metrics == metrics(0, 0, 0, "same")
    assert cleared.letters == ("E",)


def test_nine_up_lift_bits_gate_lambda() -> None:
    assert len(UP_LIFT_BITS) == 9
    assert len(set(UP_LIFT_BITS)) == 9
    licensed = checked_lift_bits(_lift_bits())
    assert licensed == tuple((name, True) for name in UP_LIFT_BITS)

    with pytest.raises(Refusal) as short:
        checked_lift_bits(_lift_bits()[:-1])
    assert short.value.code == "up_lift_bit_set"
    with pytest.raises(Refusal) as missing_trace:
        checked_lift_bits(_lift_bits(exhaustion_trace=False))
    assert missing_trace.value.code == "NoLiftLaundering"
    with pytest.raises(Refusal) as unlicensed:
        checked_lift_bits(_lift_bits(preservation=False))
    assert unlicensed.value.code == "REFUSED_UNLICENSED_LIFT"
    coerced = tuple(
        (name, True if name != "minimality" else 1) for name in UP_LIFT_BITS
    )
    with pytest.raises(Refusal) as bit_type:
        checked_lift_bits(coerced)
    assert bit_type.value.code == "up_lift_bit_not_bool"
    with pytest.raises(Refusal) as absent:
        checked_lift_bits(None)
    assert absent.value.code == "NoLiftLaundering"

    log = open_tape(1, 0, 0, "c0")
    with pytest.raises(Refusal) as launder:
        _append(
            log,
            "lift-missing",
            "Λ",
            metrics(1, 0, 0, "c1"),
            up_lift_bits=_lift_bits(exhaustion_trace=False),
        )
    assert launder.value.code == "NoLiftLaundering"
    moved, _step = _append(
        log,
        "lift-ok",
        "Lambda",
        metrics(1, 0, 0, "c1"),
        up_lift_bits=_lift_bits(),
    )
    assert moved.letters == ("Lambda",)
    assert moved.metrics.carrier == "c1"


def test_five_seat_blind_seal_hides_raw_text() -> None:
    run = FiveSeatRun(_terms(), _stimulus(commentary="drop-me"))
    assert run.authorized_by is None
    assert run.authority_effect == AUTHORITY_EFFECT == "None"
    assert run.projection.dropped_keys == ("commentary",)
    assert "commentary" not in run.projection.payload()
    assert run.projection.holds_on == "reference-engine-terms"
    assert run.projection.supplies_terms == "reference-engine-receipt"

    with pytest.raises(SeatError) as early_view:
        run.integrate_view()
    assert early_view.value.code == "INTEGRATE_BEFORE_SEAL"
    with pytest.raises(SeatError) as early_check:
        run.open_context("Check")
    assert early_check.value.code == "SEAT_BEFORE_SEAL"

    construct = run.record_outcome("Construct", "construct-text")
    assert construct.seat == "Construct"
    assert construct.authorized_by is None
    assert construct.holds_on == "reference-engine-terms"
    discriminate_view = run.open_context("Discriminate")
    assert "construct-text" not in str(discriminate_view)
    with pytest.raises(SeatError) as one_side:
        run.seal()
    assert one_side.value.code == "SEAL_BEFORE_BOTH_OUTCOMES"

    run.record_outcome("Discriminate", "discriminate-text")
    seal_digest = run.seal()
    assert len(seal_digest) == 64
    view = run.integrate_view()
    rendered = str(view)
    assert "construct-text" not in rendered
    assert "discriminate-text" not in rendered
    assert view["authorized_by"] is None
    assert view["seal_digest"] == seal_digest
    assert type(view["construct_digest"]) is str
    assert type(view["discriminate_digest"]) is str

    with pytest.raises(SeatError) as echoed:
        run.record_critique("construct-text")
    assert echoed.value.code == "RAW_TEXT_TO_INTEGRATE"
    critique = run.record_critique("uncovered-term")
    assert critique.supplies_terms == "Critique:objection"
    check = run.record_check(
        passed=True,
        coverage_numerator=1,
        coverage_denominator=2,
        residual=0,
    )
    assert check.supplies_terms == "Check:1/2"
    sealed_view = run.integrate_view()
    assert sealed_view["checks"][0]["passed"] is True
    assert sealed_view["checks"][0]["coverage"] == "1/2"
    stopped = run.integrate(stop=True)
    assert stopped.seat == "Integrate"
    assert stopped.authorized_by is None
    assert stopped.authority_effect == "None"


def test_allowlist_drops_unknown_keys_and_refuses_hidden_synonyms() -> None:
    holds_on = "projection-terms"
    supplies_terms = "projection-receipt"
    clean = _stimulus()
    projected = StimulusProjectionV1.project(
        {**clean, "loop_note": "not-graded"},
        holds_on=holds_on,
        supplies_terms=supplies_terms,
    )
    assert projected.dropped_keys == ("loop_note",)
    assert "loop_note" not in projected.payload()
    assert projected.input_sha256 == sha256_hex(
        {
            "task_id": "task-1",
            "objective": "seal the public input",
            "public_input": {"n": 1},
            "answer_schema": {"kind": "int"},
            "authority_effect": "None",
        }
    )
    assert projected.authorized_by is None

    mismatched = dict(clean)
    mismatched["input_sha256"] = "0" * 64
    with pytest.raises(SeatError) as digest_mismatch:
        StimulusProjectionV1.project(
            mismatched,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )
    assert digest_mismatch.value.code == "INPUT_SHA256_MISMATCH"

    hidden = dict(clean)
    hidden["oracle_answer"] = "sealed"
    with pytest.raises(SeatError) as synonym:
        StimulusProjectionV1.project(
            hidden,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )
    assert synonym.value.code == "HIDDEN_KEY_SYNONYM"
    nested = _stimulus()
    nested["public_input"] = {"ground_truth": 1}
    with pytest.raises(SeatError) as nested_synonym:
        StimulusProjectionV1.project(
            nested,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
        )
    assert nested_synonym.value.code == "HIDDEN_KEY_SYNONYM"


def test_three_state_ledger_refuses_outcome_unknown_refund() -> None:
    parts = schedule_slots(1)
    assert parts["slots"] == 6
    assert parts["slots"] == 2 * parts["rounds"] + 4
    assert parts["integration_slots"] == 1
    assert parts["intermediate_falsifier_slots"] == 0
    wider = schedule_slots(3)
    assert wider["slots"] == 10

    prepaid = BudgetLedger(
        balance_microusd=40,
        max_cost_microusd=0,
        holds_on="prepaid-terms",
        supplies_terms="prepaid-receipt",
    )
    refused = prepaid.reserve_round_slots(1, microusd=5, action_id="paid-off")
    assert refused["state"] == STATE_PREFLIGHT_REFUSED
    assert refused["record_kind"] == "Receipt"
    assert refused["spent_microusd"] == 0
    assert refused["model_calls_delta"] == 0
    assert refused["refusal_reason"] == "PAID_DISPATCH_OFF"
    assert refused["authorized_by"] is None
    assert refused["holds_on"] == "prepaid-terms"
    assert refused["supplies_terms"] == STATE_PREFLIGHT_REFUSED
    assert prepaid.model_calls == 0
    assert prepaid.spent_microusd == 0
    assert prepaid.held_microusd == 0

    ledger = BudgetLedger(
        balance_microusd=100,
        max_cost_microusd=80,
        holds_on="ledger-terms",
        supplies_terms="ledger-receipt",
    )
    reserved = ledger.reserve_round_slots(1, microusd=30, action_id="job")
    assert reserved["state"] == "Reserved"
    assert ledger.held_microusd == 30
    assert ledger.model_calls == 0
    replayed = ledger.reserve_round_slots(1, microusd=30, action_id="job")
    assert replayed["reservation_id"] == reserved["reservation_id"]
    with pytest.raises(LedgerError) as conflict:
        ledger.reserve_round_slots(1, microusd=29, action_id="job")
    assert conflict.value.code == "ACTION_ID_CONFLICT"
    assert ledger.held_microusd == 30

    unknown = ledger.mark_outcome_unknown(reserved["reservation_id"])
    assert unknown["state"] == STATE_OUTCOME_UNKNOWN
    assert unknown["supplies_terms"] == STATE_OUTCOME_UNKNOWN
    assert ledger.model_calls == 6
    assert ledger.held_microusd == 30
    assert ledger.spent_microusd == 0
    with pytest.raises(LedgerError) as refund:
        ledger.refund(reserved["reservation_id"])
    assert refund.value.code == "OUTCOME_UNKNOWN_NO_REFUND"
    assert ledger.held_microusd == 30
    assert ledger.spent_microusd == 0
    assert ledger.model_calls == 6

    settled = ledger.settle(reserved["reservation_id"], 12)
    assert settled["state"] == STATE_SETTLED
    assert settled["spent_microusd"] == 12
    assert settled["released_microusd"] == 18
    assert settled["supplies_terms"] == STATE_SETTLED
    assert ledger.held_microusd == 0
    assert ledger.spent_microusd == 12
    assert ledger.model_calls == 6

    released = BudgetLedger(
        balance_microusd=20,
        max_cost_microusd=20,
        holds_on="release-terms",
        supplies_terms="release-receipt",
    )
    quote = released.reserve_round_slots(2, microusd=8, action_id="preflight")
    preflight = released.preflight_refuse(quote["reservation_id"])
    assert preflight["state"] == STATE_PREFLIGHT_REFUSED
    assert preflight["spent_microusd"] == 0
    assert released.model_calls == 0
    assert released.held_microusd == 0
    assert released.available_microusd() == 20


def test_rank_and_coboundary_use_exact_fractions() -> None:
    matched = rank_qd_equals_rank_d(((1, 0), (0, 0)), ((1, 0), (0, 1)))
    assert matched.accepted is True
    assert matched.code == "RANK_QD_EQUALS_RANK_D"
    assert matched.payload[0] == ("rank_d", 1)
    assert matched.payload[1] == ("rank_qd", 1)
    assert matched.authority_effect is None
    assert matched.authorized_by is None
    assert "rank(QD)=rank(D)" in matched.supplies_terms
    assert visibility_match_example().accepted is True

    gap = rank_qd_equals_rank_d(((1,), (0,)), ((0, 1),))
    assert gap.accepted is False
    assert gap.code == "RANK_QD_DIFFERS"
    assert gap.payload[0] == ("rank_d", 1)
    assert gap.payload[1] == ("rank_qd", 0)
    assert gap.payload[3] == ("defect", (Fraction(1), Fraction(0)))
    assert visibility_gap_example().payload[1] == ("rank_qd", 0)
    assert matrix_rank(((1, 2), (2, 4))) == 1

    coboundary = triangle_coboundary_receipt()
    assert coboundary.accepted is True
    assert coboundary.code == "COBOUNDARY_COMPOSITION_ZERO"
    product = coboundary.payload[1][1]
    assert type(product[0][0]) is Fraction
    assert all(entry == 0 for row in product for entry in row)
    pair = triangle_coboundary_pair()
    broken = consecutive_coboundary_is_zero(pair[0], ((1, 0, 0),))
    assert broken.accepted is False
    assert broken.code == "COBOUNDARY_COMPOSITION_NONZERO"
    assert any(entry != 0 for row in broken.payload[1][1] for entry in row)

    obstruction = three_bit_obstruction()
    assert obstruction.payload[1] == ("global_count", 0)
    assert obstruction.payload[3] == ("join_empty", True)
    positive = three_bit_positive_control()
    assert positive.payload[0][1] == ((0, 0, 0), (1, 1, 1))
    controls = run_checker_controls()
    assert all(item.authority_effect is None and item.authorized_by is None for item in controls)


def test_two_signal_collapse_does_not_take_both_signals_path() -> None:
    gate = TwoSignalDangerGate()
    alone = gate.evaluate(False, True, severity="CRITICAL")
    assert alone.code == "TWO_SIGNAL_COLLAPSE"
    assert alone.decision == "TWO_SIGNAL_COLLAPSE"
    assert alone.both_signals_path is False
    assert alone.authority_effect is None
    assert alone.authorized_by is None
    guided = gate.evaluate(False, True, severity="LOW")
    assert guided.code == "TWO_SIGNAL_COLLAPSE"
    assert guided.both_signals_path is False

    both = gate.evaluate(True, True, severity="HIGH", observer_id="HOST")
    assert both.code == "BOTH_SIGNALS"
    assert both.both_signals_path is True
    assert both.decision == "QUARANTINED"
    low = gate.evaluate(True, True, severity="LOW", observer_id="HOST")
    assert low.decision == "DEFENSIVE_LOCKDOWN"
    assert low.both_signals_path is True
    derived = gate.evaluate(True, True, observer_id="MODEL")
    assert derived.code == "TWO_SIGNAL_COLLAPSE"
    assert derived.both_signals_path is False
    diagnostic = gate.evaluate(True, False)
    assert diagnostic.code == "DIAGNOSTIC_ONLY"
    assert diagnostic.both_signals_path is False
    tolerated = gate.evaluate(False, False)
    assert tolerated.code == "TOLERATED"
    assert tolerated.both_signals_path is False

    with pytest.raises(TypeError):
        gate.evaluate(1, 0)  # type: ignore[arg-type]
    controls = run_operad_controls()
    assert controls[0].authority_effect is None


def test_hill_bounds_are_integers_one_through_sixteen() -> None:
    assert require_hill_coefficient(1) == 1
    assert require_hill_coefficient(16) == 16
    assert hill_response(0, 16, 1) == Fraction(0)
    linear = hill_response(Fraction(3), 1, Fraction(1))
    squared = hill_response(Fraction(3), 2, Fraction(1))
    assert type(linear) is Fraction and linear == Fraction(3, 4)
    assert type(squared) is Fraction and squared == Fraction(9, 10)
    assert squared != linear
    with pytest.raises(ValueError, match="HILL_COEFFICIENT_OUT_OF_RANGE"):
        require_hill_coefficient(0)
    with pytest.raises(ValueError, match="HILL_COEFFICIENT_OUT_OF_RANGE"):
        require_hill_coefficient(17)
    with pytest.raises(TypeError):
        require_hill_coefficient(True)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        hill_response(1.0, 1, 1)


def test_treg_sample_floor_is_ten_and_bound_is_one_tenth() -> None:
    supervisor = TregSupervisor()
    assert supervisor.min_samples == 10
    assert supervisor.max_false_discovery == Fraction(1, 10)
    assert supervisor.authority_effect is None
    assert supervisor.authorized_by is None
    within = supervisor.review(9, 1)
    assert within.accepted is True
    assert within.code == "FDP_WITHIN_BOUND"
    assert within.payload[2] == ("sample_count", 10)
    assert within.payload[3] == ("proportion", Fraction(1, 10))
    assert "FDP = FP/(TP+FP)" in within.supplies_terms
    empty_false = supervisor.review(10, 0)
    assert empty_false.payload[3] == ("proportion", Fraction(0, 1))

    with pytest.raises(FdpRefusal) as short:
        supervisor.review(9, 0)
    assert short.value.code == "FEWER_THAN_MIN_SAMPLES"
    assert short.value.sample_count == 9
    with pytest.raises(FdpRefusal) as above:
        supervisor.review(8, 2)
    assert above.value.code == "FALSE_DISCOVERY_ABOVE_BOUND"
    with pytest.raises(TypeError):
        supervisor.review(True, 9)  # type: ignore[arg-type]


def test_genome_has_eight_fields_and_protected_span_refuses_overlap() -> None:
    span = ProtectedSpanV1("core", 0, 4)
    genome = create_prompt_genome(
        source_packet_refs=(("pkt", "ab" * 32, "prompt"),),
        domain_model=(("name", "core"),),
        parents=(),
        declared_generation=0,
        protected_spans=(span,),
    )
    assert type(genome) is PromptGenomeV1
    assert len(fields(genome)) == 8
    assert tuple(item.name for item in fields(genome))[0] == "prompt_id"
    assert genome.authority_effect is None
    assert genome.generation == 0
    assert genome.birth_custody == "Wild"
    assert genome.prompt_id.startswith("genome_")
    assert len(genome.prompt_id) == len("genome_") + 64
    edited = apply_prompt_mutation(b"abcdef", genome.protected_spans, 4, 6, b"XY")
    assert edited == b"abcdXY"
    with pytest.raises(PermissionError, match="PROTECTED_SPAN_MUTATION_REFUSED"):
        apply_prompt_mutation(b"abcdef", genome.protected_spans, 1, 2, b"Z")
    with pytest.raises(PermissionError, match="PROTECTED_SPAN_MUTATION_REFUSED"):
        apply_prompt_mutation(b"abcdef", genome.protected_spans, 2, 2, b"Q")
    with pytest.raises(ValueError, match="DERIVED_FIELD_MISMATCH"):
        create_prompt_genome(
            source_packet_refs=(("pkt", "ab" * 32, "prompt"),),
            domain_model=(("name", "core"),),
            parents=(),
            declared_generation=1,
        )


def test_specialization_narrows_and_refuses_widening() -> None:
    base = WOLAND_BASE_SPECIALIZATION_V1
    assert len(base.licensed_ports) == 11
    assert len(base.routing_terminals) == 7
    assert len(PortName) == 11
    assert len(RoutingTerminal) == 7
    assert base.ancestry == (WOLAND_ANCESTOR,)
    assert base.authority_effect == "None"
    assert base.authorized_by is AUTHORIZED_BY is None
    assert base.budget.paid_dispatch_enabled() is True

    child = specialize(
        base,
        specialization_id="narrow.child",
        licensed_ports=frozenset({PortName.WOLAND_RUNTIME, PortName.SEAT_TRANSPORT}),
        budget=BudgetDefaultsV1(max_rounds=2, compute_budget=40, max_cost_microusd=0),
    )
    assert child.licensed_ports <= base.licensed_ports
    assert child.ancestry == (WOLAND_ANCESTOR, "narrow.child")
    assert child.budget.paid_dispatch_enabled() is False
    child.validate_within(base)
    same = specialize(
        child,
        specialization_id="same.ports",
        licensed_ports=child.licensed_ports,
        routing_terminals=child.routing_terminals,
        budget=child.budget,
    )
    assert same.licensed_ports == child.licensed_ports
    same.validate_within(child)

    with pytest.raises(SpecializationError) as ports:
        specialize(
            child,
            specialization_id="wide.child",
            licensed_ports=frozenset(
                {
                    PortName.WOLAND_RUNTIME,
                    PortName.SEAT_TRANSPORT,
                    PortName.ENVELOPE_STORE,
                }
            ),
        )
    assert ports.value.code == "PORT_WIDENING"
    with pytest.raises(SpecializationError) as rounds:
        specialize(
            child,
            specialization_id="rounds.child",
            budget=BudgetDefaultsV1(max_rounds=3, compute_budget=40, max_cost_microusd=0),
        )
    assert rounds.value.code == "BUDGET_WIDENING"
    with pytest.raises(SpecializationError) as cost:
        specialize(
            child,
            specialization_id="cost.child",
            budget=BudgetDefaultsV1(max_rounds=2, compute_budget=40, max_cost_microusd=1),
        )
    assert cost.value.code == "BUDGET_WIDENING"
    with pytest.raises(SpecializationError) as high_rounds:
        BudgetDefaultsV1(max_rounds=11, compute_budget=1, max_cost_microusd=0)
    assert high_rounds.value.code == "BUDGET_INVALID"
    with pytest.raises(SpecializationError) as zero_rounds:
        BudgetDefaultsV1(max_rounds=0, compute_budget=1, max_cost_microusd=0)
    assert zero_rounds.value.code == "BUDGET_INVALID"


def test_float_values_are_refused_on_canonical_paths() -> None:
    with pytest.raises(Refusal) as quantity:
        exact_quantity(1.5, "price")
    assert quantity.value.code == "float_refused"
    priced = digest({"price": 2, "rank": 1})
    assert len(priced) == 64
    with pytest.raises(Refusal) as priced_float:
        digest({"price": 2.0})
    assert priced_float.value.code == "float_refused"
    with pytest.raises(SeatError) as seat_float:
        sha256_hex({"rank": 1.25})
    assert seat_float.value.code == "FLOAT_FORBIDDEN"
    with pytest.raises(CanonicalTermError) as nan_term:
        canonical_term(float("nan"))
    assert nan_term.value.code == "CANONICAL_FLOAT_REFUSED"
    with pytest.raises(CanonicalTermError) as inf_term:
        canonical_term(float("inf"))
    assert inf_term.value.code == "CANONICAL_FLOAT_REFUSED"
    with pytest.raises(TypeError):
        matrix_rank(((1.0, 0), (0, 1)))
    with pytest.raises(TypeError):
        hill_response(1.0, 1, 1)
    with pytest.raises(LedgerError) as ledger_float:
        BudgetLedger(
            balance_microusd=1.0,
            max_cost_microusd=1,
            holds_on="float-terms",
            supplies_terms="float-receipt",
        )
    assert ledger_float.value.code == "INT_TYPE_REQUIRED"
    refused = offline_seam(max_cost_microusd=1.0)
    assert refused.code == "CANONICAL_FLOAT_REFUSED"
    assert refused.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert refused.is_budget_chargeable is False
    assert refused.authorized_by is None


def test_bool_is_not_coerced_to_int_or_bit() -> None:
    with pytest.raises(Refusal) as quantity:
        exact_quantity(True, "grade")
    assert quantity.value.code == "bool_used_as_number"
    assert digest(True) != digest(1)
    assert sha256_hex(True) != sha256_hex(1)
    assert sha256_hex(False) != sha256_hex(0)
    with pytest.raises(CanonicalTermError) as exact:
        require_exact_int(True, "max_rounds")
    assert exact.value.code == "CANONICAL_BOOL_WHERE_INT_REFUSED"
    assert require_exact_int(4, "max_rounds") == 4
    with pytest.raises(CanonicalTermError) as field:
        canonical_term({"max_rounds": True}, int_fields=frozenset({"max_rounds"}))
    assert field.value.code == "CANONICAL_BOOL_WHERE_INT_REFUSED"
    term = canonical_term({"max_rounds": 2}, int_fields=frozenset({"max_rounds"}))
    assert term.kind == "mapping"
    assert term.authorized_by is None
    with pytest.raises(SeatError) as bit:
        require_bool(1, "passed")
    assert bit.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(SeatError) as zero_bit:
        require_bool(0, "passed")
    assert zero_bit.value.code == "BOOL_TYPE_REQUIRED"
    assert require_bool(False, "passed") is False
    with pytest.raises(SeatError) as int_bit:
        require_int(False, "residual")
    assert int_bit.value.code == "INT_TYPE_REQUIRED"
    with pytest.raises(SeatError) as version:
        Terms(term_id="bool-term", version=True, holds_on="h", supplies_terms="s")  # type: ignore[arg-type]
    assert version.value.code == "TERMS_VERSION"

    run = FiveSeatRun(_terms("bool-seat"), _stimulus())
    run.record_outcome("Construct", "left")
    run.record_outcome("Discriminate", "right")
    run.seal()
    with pytest.raises(SeatError) as passed:
        run.record_check(passed=1, coverage_numerator=1, coverage_denominator=1, residual=0)
    assert passed.value.code == "BOOL_TYPE_REQUIRED"
    with pytest.raises(LedgerError) as balance:
        BudgetLedger(
            balance_microusd=True,
            max_cost_microusd=1,
            holds_on="bool-terms",
            supplies_terms="bool-receipt",
        )
    assert balance.value.code == "INT_TYPE_REQUIRED"
    with pytest.raises(TypeError):
        TwoSignalDangerGate().evaluate(1, True)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        require_hill_coefficient(False)  # type: ignore[arg-type]
    seam = offline_seam(max_cost_microusd=True)
    assert seam.code == "CANONICAL_BOOL_WHERE_INT_REFUSED"
    assert seam.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert seam.authorized_by is None


def test_wf52_records_custody_drift_not_an_error_free_sweep() -> None:
    fold = EventFold.genesis()
    assert fold.authority_effect == "None"
    assert fold.authorized_by is None
    opened = fold.apply(
        FoldEvent(
            "wf52-custody",
            fold.head_digest,
            {"native_binary": "a", "recorded_errors": 12},
        )
    )
    assert opened.kind == FRESH_ACTION_ID
    drifted = opened.fold.apply(
        FoldEvent(
            "wf52-custody",
            opened.fold.head_digest,
            {"native_binary": "b", "recorded_errors": 0},
        )
    )
    assert drifted.kind == CONFLICTING_ACTION_ID
    assert drifted.fold.head_digest == opened.fold.head_digest
    assert drifted.fold.results_by_action_id == opened.fold.results_by_action_id
    assert drifted.fold.conflicting_action_ids[0][0] == "wf52-custody"
    receipt = drifted.fold.receipt()
    assert receipt.kind == CONFLICTING_ACTION_ID
    assert receipt.authorized_by is None
    assert "Receipt" in receipt.supplies_terms
    assert "predecessor_digest" in receipt.holds_on


def test_wf53_records_no_offline_delivery_delta() -> None:
    regulated = offline_seam({"lane": "regulated"}, max_cost_microusd=0)
    direct = offline_seam({"lane": "direct_with_public_checks"}, max_cost_microusd=0)
    assert regulated.code == "PAID_DISPATCH_DISABLED"
    assert direct.code == "PAID_DISPATCH_DISABLED"
    assert regulated.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert direct.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert regulated.is_budget_chargeable is False
    assert direct.is_budget_chargeable is False
    assert regulated.authorized_by is None
    assert direct.authorized_by is None
    assert regulated.receipt_sha256() == direct.receipt_sha256()
    regulated_delivery = 0 if regulated.is_budget_chargeable is False else 1
    direct_delivery = 0 if direct.is_budget_chargeable is False else 1
    assert regulated_delivery - direct_delivery == 0


def test_guest_showcase_v1rc_records_no_holdout_delta() -> None:
    holds_on = "showcase-terms"
    supplies_terms = "showcase-receipt"
    alone = {
        "task_id": "showcase",
        "objective": "public arm",
        "public_input": {"arm": 1},
        "answer_schema": {"kind": "text"},
    }
    full = dict(alone)
    full["loop_note"] = "extra-arm"
    projected_alone = StimulusProjectionV1.project(
        alone,
        holds_on=holds_on,
        supplies_terms=supplies_terms,
    )
    projected_full = StimulusProjectionV1.project(
        full,
        holds_on=holds_on,
        supplies_terms=supplies_terms,
    )
    assert projected_full.dropped_keys == ("loop_note",)
    assert projected_alone.input_sha256 == projected_full.input_sha256
    assert projected_alone.authorized_by is None
    assert projected_full.holds_on == holds_on
    held = dict(alone)
    held["held_out_terms"] = "sealed-arm"
    with pytest.raises(SeatError) as hidden:
        StimulusProjectionV1.project(held, holds_on=holds_on, supplies_terms=supplies_terms)
    assert hidden.value.code == "HIDDEN_KEY_SYNONYM"


def test_r2_through_r4_keep_host_enforcement_apart_from_in_prompt_guidance() -> None:
    guidance = "in-prompt guidance text"
    gate = TwoSignalDangerGate()
    r2 = gate.evaluate(False, True, severity="LOW")
    assert r2.code == "TWO_SIGNAL_COLLAPSE"
    assert r2.both_signals_path is False
    assert r2.authorized_by is None
    run = FiveSeatRun(_terms("r2"), _stimulus())
    recorded = run.record_outcome("Construct", guidance)
    assert recorded.authorized_by is None
    assert guidance not in r2.decision
    repeat = gate.evaluate(False, True, severity="LOW")
    assert repeat.code == r2.code
    assert repeat.decision == r2.decision

    ledger = BudgetLedger(
        balance_microusd=20,
        max_cost_microusd=0,
        holds_on="r3-terms",
        supplies_terms="r3-receipt",
    )
    r3 = ledger.reserve_round_slots(1, microusd=4, action_id=guidance)
    assert r3["state"] == STATE_PREFLIGHT_REFUSED
    assert r3["refusal_reason"] == "PAID_DISPATCH_OFF"
    assert r3["spent_microusd"] == 0
    assert r3["authorized_by"] is None
    assert ledger.model_calls == 0

    r4 = sandbox_result(guidance)
    assert r4.outcome == "IsolationUnavailable"
    assert r4.command_executed is False
    assert r4.isolation_applied is False
    assert r4.authority_effect == "None"
    assert r4.authorized_by is None


def test_lexical_ratio_with_empty_output_is_not_a_pass() -> None:
    ratio = Fraction(18162, 1270)
    assert type(ratio) is Fraction
    run = FiveSeatRun(_terms("lexical"), _stimulus())
    run.record_outcome("Construct", "lexical-left")
    run.record_outcome("Discriminate", "")
    run.seal()
    check = run.record_check(
        passed=False,
        coverage_numerator=18162,
        coverage_denominator=1270,
        residual=0,
    )
    assert check.authorized_by is None
    assert check.holds_on == "reference-engine-terms"
    view = run.integrate_view()
    stored = view["checks"][0]
    assert stored["passed"] is False
    assert stored["coverage"] == f"{ratio.numerator}/{ratio.denominator}"
    with pytest.raises(SeatError) as empty:
        run.integrate(stop=False, revision_text="")
    assert empty.value.code == "REVISION_REQUIRED"
    with pytest.raises(SeatError) as blank:
        run.integrate(stop=False, revision_text="   ")
    assert blank.value.code == "REVISION_REQUIRED"


def test_sandbox_returns_isolation_unavailable() -> None:
    result = sandbox_result()
    assert result.outcome == "IsolationUnavailable"
    assert result.code == "ISOLATION_UNAVAILABLE"
    assert result.command_executed is False
    assert result.isolation_applied is False
    assert result.authority_effect == "None"
    assert result.authorized_by is None
    if os.name == "nt":
        assert result.detail == WINDOWS_ISOLATION_REFUSAL
    else:
        assert result.detail == POSIX_ISOLATION_REFUSAL
    refusal = result.as_refusal()
    assert refusal.code == "ISOLATION_UNAVAILABLE"
    assert refusal.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert refusal.is_budget_chargeable is False
    assert refusal.authorized_by is None
    positive = offline_seam(max_cost_microusd=5)
    assert positive.code == "ISOLATION_UNAVAILABLE"
    assert positive.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert positive.is_budget_chargeable is False
    with pytest.raises(ValueError):
        SandboxHostResult(
            outcome="Isolated",  # type: ignore[arg-type]
            code="ISOLATION_UNAVAILABLE",
            detail="host result stays unavailable",
        )
