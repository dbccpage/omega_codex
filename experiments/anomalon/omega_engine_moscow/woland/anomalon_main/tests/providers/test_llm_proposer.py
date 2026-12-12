"""
Tests for the retired plan-02 session adapter (`llm_proposer`).

Before retirement all seven session tests failed with
``RESEARCH_GOVERNOR_UNAVAILABLE``: the adapter searched deleted research folders
for its governor. The session runtime now refuses with ``RUNTIME_RETIRED`` before
calling the model, and the move parser refuses malformed claims instead of
dropping keys or converting floats.
"""

from fractions import Fraction

import pytest

from omega_engine_operations.domain.rop.result import Refusal
from omega_engine_woland.infrastructure.providers.adapters.llm_proposer import (
    MalformedMove,
    ProposerRuntimeRetired,
    claims_from_json,
    parse_move,
    run_governed_session,
    scripted_proposer,
)

VERTS = ["a", "b", "c"]
EDGES = [("a", "b", 1), ("b", "c", 2), ("c", "a", 2)]


def test_governed_session_is_retired_with_a_typed_refusal():
    calls = []

    def model(prompt):
        calls.append(prompt)
        return '{"move_type": "VERIFY", "obligation": "ZERO_OBSTRUCTION"}'

    with pytest.raises(ProposerRuntimeRetired) as caught:
        run_governed_session(model, VERTS, EDGES, "reduce the holonomy", max_turns=3)
    assert caught.value.code == "RUNTIME_RETIRED"
    assert isinstance(caught.value.refusal, Refusal)
    assert caught.value.refusal.code == "RUNTIME_RETIRED"
    assert calls == [], "a retired runtime must not call the model"


def test_retirement_does_not_depend_on_the_research_tree(monkeypatch):
    # The old loader globbed research/ and papers/; a retired runtime reads nothing.
    import pathlib

    def no_glob(self, pattern):
        raise AssertionError(f"retired runtime searched the tree for {pattern}")

    monkeypatch.setattr(pathlib.Path, "glob", no_glob)
    with pytest.raises(ProposerRuntimeRetired):
        run_governed_session(scripted_proposer([]), VERTS, EDGES, "demand")


def test_exact_claims_are_read_exactly():
    move = {"move_type": "CUT", "proposed_claims": {"a->b": -2, "b->c": "1/3", "c->a": "0"}}
    assert claims_from_json(move) == {
        ("a", "b"): Fraction(-2),
        ("b", "c"): Fraction(1, 3),
        ("c", "a"): Fraction(0),
    }


@pytest.mark.parametrize(
    "key",
    ["ab", "a->b->c", "a,b", " a->b", "a ->b", "->b", "a->", "a-> b", ""],
)
def test_malformed_claim_key_refuses_the_move_instead_of_being_dropped(key):
    """Counterexample: the old parser skipped a key without '->' or ','."""
    move = {"proposed_claims": {"a->b": 1, key: 2}}
    with pytest.raises(MalformedMove) as caught:
        claims_from_json(move)
    assert caught.value.code == "MALFORMED_MOVE"


@pytest.mark.parametrize("value", [0.5, 1.0, True, False, None, "0.5", "1e3", "2/4", "1/0", "+1", [1]])
def test_inexact_claim_value_is_refused_not_converted(value):
    """Counterexample: the old parser turned 0.5 into 1/2 and 1.0 into 1."""
    with pytest.raises(MalformedMove):
        claims_from_json({"proposed_claims": {"a->b": value}})


@pytest.mark.parametrize("move", [{}, {"proposed_claims": None}, {"proposed_claims": []}])
def test_missing_claim_object_is_refused_not_read_as_empty(move):
    with pytest.raises(MalformedMove):
        claims_from_json(move)


def test_parse_move_and_scripted_proposer_are_kept():
    assert parse_move('noise {"move_type": "VERIFY"} tail') == {"move_type": "VERIFY"}
    assert parse_move("The proposal looks correct to me; shipping it.") is None
    assert parse_move("[1, 2]") is None
    model = scripted_proposer([{"move_type": "ASSERT", "u": "a", "v": "b", "value": 1}])
    assert parse_move(model("p")) == {"move_type": "ASSERT", "u": "a", "v": "b", "value": 1}
    assert parse_move(model("p")) == {"move_type": "VERIFY", "obligation": "ZERO_OBSTRUCTION"}


@pytest.mark.parametrize(
    "raw",
    [
        '{"move_type": "CUT", "proposed_claims": {"a->b": 1, "a->b": 5}}',
        '{"move_type": "CUT", "move_type": "VERIFY", "proposed_claims": {"a->b": 1}}',
        'noise {"proposed_claims": {"b->c": "1/2", "b->c": "1/3"}} tail',
    ],
)
def test_duplicate_json_keys_are_refused_not_collapsed(raw):
    """Counterexample: plain json.loads read {"a->b":1,"a->b":5} as a->b = 5."""
    with pytest.raises(MalformedMove) as caught:
        parse_move(raw)
    assert caught.value.code == "MALFORMED_MOVE"
    assert "duplicate JSON key" in str(caught.value)
