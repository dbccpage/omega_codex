"""Pivotal seats of a standard-proposal decision, and the frozen Rust parity fixture.

AuthorityEffect: None.

A seat is pivotal iff changing only its position (AYE, NAY, ABSTAIN, NOT_CAST) changes the
outcome. Pivotality is computed by the native engine (``council_standard_decision``) through
``RustDecisionDefender.pivotal_seats``. The brute-force check below rebuilds a real Python
``CouncilDecision`` for every alternative position, so it shares no arithmetic with Rust.
"""

import ast
import itertools
import json
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_governance.domain.council_deliberation.decision import (
    STANDARD_POLICY,
    CouncilDecision,
    CouncilSeat,
    DecisionContext,
    SeatRole,
    SignedBallot,
    outcome_from_weights,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice
from omega_engine_governance.infrastructure.council_deliberation.rust_decision_defender import (
    RustDecisionDefender,
)
from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary
from omega_engine_operations.domain.rop.result import Err

AYE, NAY, ABSTAIN = CouncilVoteChoice.AYE, CouncilVoteChoice.NAY, CouncilVoteChoice.ABSTAIN
POSITIONS = (AYE, NAY, ABSTAIN, None)
DEFENDER = RustDecisionDefender()
native = pytest.mark.skipif(
    isinstance(locate_host_binary(), Err), reason="native Symbol Game host is not built"
)
FIXTURE_PATH = (
    Path(__file__).resolve().parents[3]
    / "omega_engine/crates_rs/tests/omega_contracts/fixtures/python_council_standard_decision_v1.json"
)


def pivotal_seat_ids(decision):
    return DEFENDER.pivotal_seats(decision)


def decision(seats, positions):
    """``positions`` maps seat id to a CouncilVoteChoice or None (no ballot)."""
    context = DecisionContext(
        "council", "roster-1", tuple(seats), "motion", 1,
        Digest("1" * 64), Digest("2" * 64), Digest("3" * 64), STANDARD_POLICY,
    )
    ballots = tuple(
        SignedBallot("session", context.digest, "principal", seat_id, "grant", choice, "0" * 64)
        for seat_id, choice in positions.items()
        if choice is not None
    )
    return CouncilDecision(context, ballots)


def brute_force_pivotal(seats, positions):
    pivotal = []
    current = decision(seats, positions).outcome
    for seat in seats:
        if seat.role is not SeatRole.VOTER or seat.recused:
            continue
        for alternative in POSITIONS:
            if alternative == positions.get(seat.seat_id):
                continue
            moved = {**positions, seat.seat_id: alternative}
            if decision(seats, moved).outcome != current:
                pivotal.append(seat.seat_id)
                break
    return tuple(sorted(pivotal))


@pytest.mark.parametrize(
    ("electorate", "participating", "aye", "expected"),
    [
        (Fraction(2), Fraction(1), Fraction(1), "NO_QUORUM"),
        (Fraction(2), Fraction(3, 2), Fraction(1), "SUPPORTED_PROPOSAL"),
        (Fraction(3), Fraction(2), Fraction(1), "REJECTED"),
        (Fraction(3), Fraction(2), Fraction(3, 2), "SUPPORTED_PROPOSAL"),
    ],
)
def test_outcome_from_weights_is_the_standard_rule(electorate, participating, aye, expected) -> None:
    assert outcome_from_weights(electorate, participating, aye) == expected


def test_the_decision_outcome_still_comes_from_the_shared_rule() -> None:
    seats = (CouncilSeat("A", Fraction(1)), CouncilSeat("B", Fraction(1)))
    assert decision(seats, {"A": AYE, "B": None}).outcome == "NO_QUORUM"
    assert decision(seats, {"A": AYE, "B": AYE}).outcome == "SUPPORTED_PROPOSAL"


@native
def test_the_dictator_is_the_only_pivotal_seat() -> None:
    seats = (CouncilSeat("A", Fraction(5)), CouncilSeat("B", Fraction(1)), CouncilSeat("C", Fraction(1)))
    held = {"A": AYE, "B": NAY, "C": NAY}
    assert pivotal_seat_ids(decision(seats, held)) == ("A",)


@native
def test_a_dummy_and_a_recused_seat_are_never_pivotal() -> None:
    seats = (
        CouncilSeat("A", Fraction(2)),
        CouncilSeat("B", Fraction(2)),
        CouncilSeat("C", Fraction(1, 100)),
        CouncilSeat("R", Fraction(5), recused=True),
        CouncilSeat("O", Fraction(0), SeatRole.OBSERVER),
    )
    held = {"A": AYE, "B": AYE, "C": AYE}
    assert pivotal_seat_ids(decision(seats, held)) == ()


@native
def test_staying_silent_is_a_position() -> None:
    seats = tuple(CouncilSeat(name, Fraction(1)) for name in "ABCD")
    held = {"A": AYE, "B": AYE, "C": None, "D": None}
    assert decision(seats, held).outcome == "NO_QUORUM"
    assert pivotal_seat_ids(decision(seats, held)) == ("C", "D")


@native
def test_an_empty_ballot_set_reports_the_seats_that_can_reach_quorum_alone() -> None:
    seats = (CouncilSeat("A", Fraction(3)), CouncilSeat("B", Fraction(1)), CouncilSeat("C", Fraction(1)))
    assert pivotal_seat_ids(decision(seats, {})) == ("A",)


@native
def test_pivotal_ids_are_sorted_by_seat_id() -> None:
    seats = (CouncilSeat("b", Fraction(1)), CouncilSeat("a", Fraction(1)), CouncilSeat("c", Fraction(1)))
    held = {"a": AYE, "b": AYE, "c": NAY}
    assert pivotal_seat_ids(decision(seats, held)) == ("a", "b")


@native
def test_pivotality_matches_a_brute_force_recount_over_every_small_roster() -> None:
    weights = (Fraction(1, 2), Fraction(1), Fraction(2))
    states = (None, AYE, NAY, ABSTAIN)
    checked = 0
    for size in (1, 2, 3):
        for roster in itertools.combinations_with_replacement(weights, size):
            seats = tuple(CouncilSeat(f"s{i}", weight) for i, weight in enumerate(roster))
            for held_states in itertools.product(states, repeat=size):
                held = {f"s{i}": state for i, state in enumerate(held_states)}
                checked += 1
                # One native call per row is a subprocess; every eighth row is sent here.
                # The exhaustive 10,790-row sweep runs in Rust against the frozen capture.
                if checked % 8 == 0:
                    assert pivotal_seat_ids(decision(seats, held)) == brute_force_pivotal(seats, held)
    assert checked == (3 * 4) + (6 * 16) + (10 * 64)


@native
def test_a_replaced_seat_set_changes_the_report_not_the_input() -> None:
    seats = (CouncilSeat("A", Fraction(1)), CouncilSeat("B", Fraction(1)))
    original = decision(seats, {"A": AYE, "B": AYE})
    context = replace(original.context, seats=(CouncilSeat("A", Fraction(1)),))
    shrunk = CouncilDecision(context, ())
    assert pivotal_seat_ids(original) == ("A", "B")
    assert pivotal_seat_ids(shrunk) == ("A",)


# -- the frozen Rust parity fixture --------------------------------------------------
# Written on 2026-11-08 and earlier by the retired Python rule; the generator can be read
# at git 7616a1e03. The rows are checked here against the Python outcome rule that remains
# in ``decision.py`` and an independent brute-force recount.


def test_the_fixture_sweep_pivotal_seats_equal_the_brute_force_recount() -> None:
    fixture = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"))
    assert fixture["freeze"] == "python-oegov003-standard-proposal-v1"
    rows = fixture["sweep"]
    assert len(rows) == 10_790
    for row in rows[:: max(1, len(rows) // 400)]:
        weights_text, code, outcome, pivotal = row.split("|")
        weights = tuple(Fraction(text) for text in weights_text.split(","))
        seats = tuple(CouncilSeat(f"s{i}", weight, recused=code[i] == "R") for i, weight in enumerate(weights))
        held = {
            f"s{i}": {"A": AYE, "N": NAY, "B": ABSTAIN}.get(state)
            for i, state in enumerate(code)
            if state in "ANB-"
        }
        assert decision(seats, held).outcome == outcome
        assert ",".join(s.removeprefix("s") for s in brute_force_pivotal(seats, held)) == pivotal


TALLY_MODULES = (
    "domain/council_deliberation/decision.py",
    "domain/council_deliberation/decision_defenses.py",
    "domain/swarm_control/quorum_threshold.py",
    "domain/swarm_control/council_bridge.py",
)


@pytest.mark.parametrize("relative", TALLY_MODULES)
def test_no_float_literal_float_name_or_true_division_in_a_tally_path(relative) -> None:
    root = Path(__file__).resolve().parents[2]
    tree = ast.parse((root / relative).read_text(encoding="utf-8"))
    offences = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value) is float:
            offences.append(f"float literal at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id == "float":
            offences.append(f"name float at line {node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            offences.append(f"true division at line {node.lineno}")
        elif isinstance(node, ast.Attribute) and node.attr in {"isfinite", "isnan"}:
            offences.append(f"{node.attr} at line {node.lineno}")
    assert offences == []
