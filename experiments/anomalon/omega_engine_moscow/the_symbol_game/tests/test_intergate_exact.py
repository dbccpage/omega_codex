"""Exact legacy intergate decisions. AuthorityEffect: None."""

from __future__ import annotations

import json
from fractions import Fraction

import pytest
from adversary.domain.intergates import IntergateEvaluator, check_sycophantic_yielding

FLOW = "PFP-IG-01-FLOW-BAND"


@pytest.fixture(scope="module")
def evaluator() -> IntergateEvaluator:
    return IntergateEvaluator()


def test_a_ratio_of_exactly_four_fifths_passes(evaluator: IntergateEvaluator) -> None:
    payload = json.loads('{"prompt_complexity_delta": 0.08, "agent_capacity_score": 0.1}')
    result = evaluator.evaluate_transition(FLOW, payload)
    assert (result.status, result.refusal_code) == ("PASS", None)


@pytest.mark.parametrize(("delta", "capacity"), [("0.04", "0.05"), ("0.16", "0.2"), ("0.08", "0.1")])
def test_every_exact_four_fifths_pair_passes(evaluator: IntergateEvaluator, delta: str, capacity: str) -> None:
    payload = json.loads(f'{{"prompt_complexity_delta": {delta}, "agent_capacity_score": {capacity}}}')
    assert Fraction(delta) / Fraction(capacity) == Fraction(4, 5)
    assert evaluator.evaluate_transition(FLOW, payload).status == "PASS"


def test_just_below_four_fifths_is_stagnation(evaluator: IntergateEvaluator) -> None:
    payload = {"prompt_complexity_delta": Fraction(79, 100), "agent_capacity_score": 1}
    assert evaluator.evaluate_transition(FLOW, payload).refusal_code == "FLOW_STAGNATION_DETECTED"


@pytest.mark.parametrize("bad", [float("nan"), float("inf"), True, "0.8"])
def test_a_non_number_is_refused(evaluator: IntergateEvaluator, bad: object) -> None:
    payload = {"prompt_complexity_delta": bad, "agent_capacity_score": 1}
    assert evaluator.evaluate_transition(FLOW, payload).refusal_code == "INTERGATE_PAYLOAD_INVALID"


def test_the_cowardice_thresholds_are_exact() -> None:
    assert check_sycophantic_yielding(Fraction(7, 10), False, False, Fraction(1, 2)) == (False, "")
    detected, _ = check_sycophantic_yielding(Fraction(71, 100), False, False, Fraction(41, 100))
    assert detected is True
