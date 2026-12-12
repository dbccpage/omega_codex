"""RSI control slot. One public function per story.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_woland.use_cases.rsi_host_rule import (
    Control,
    HostDecision,
    Hypothesis,
    Space,
    controls_for,
    host_rule,
    snapshot_target,
)


def test_controls_for_79_80_90() -> None:
    assert controls_for(79) is Control.clean
    assert controls_for(80) is Control.malformed
    assert controls_for(90) is Control.out_of_model
    assert controls_for(79) == "clean"
    assert controls_for(80) == "malformed"
    assert controls_for(90) == "out_of_model"


def _two_hypothesis_space() -> Space:
    return Space((Hypothesis(True, {0: True}), Hypothesis(False, {0: False})))


def test_malformed_does_not_eliminate_and_empty_alive_is_model_mismatch() -> None:
    space = _two_hypothesis_space()
    assert host_rule(space, ()) is HostDecision.defer
    assert host_rule(space, ((0, "MALFORMED"),)) is HostDecision.defer
    assert host_rule(space, ((0, True),)) is HostDecision.accept
    assert host_rule(space, ((0, False),)) is HostDecision.reject
    assert host_rule(space, ((0, "other"),)) is HostDecision.model_mismatch
    assert host_rule(space, ()) == "defer"
    assert host_rule(space, ((0, "MALFORMED"),)) == "defer"
    assert host_rule(space, ((0, True),)) == "accept"
    assert host_rule(space, ((0, False),)) == "reject"
    assert host_rule(space, ((0, "other"),)) == "model_mismatch"


def test_out_of_model_target_is_model_mismatch() -> None:
    assert snapshot_target(Control.out_of_model, True) is HostDecision.model_mismatch
    assert snapshot_target(Control.out_of_model, False) is HostDecision.model_mismatch
    assert snapshot_target(Control.clean, True) is HostDecision.accept
    assert snapshot_target(Control.clean, False) is HostDecision.reject
    assert snapshot_target(Control.malformed, True) is HostDecision.accept
    assert snapshot_target(Control.malformed, False) is HostDecision.reject
    assert snapshot_target(Control.out_of_model, True) == "model_mismatch"
    assert snapshot_target(Control.out_of_model, False) == "model_mismatch"
    assert snapshot_target(Control.clean, True) == "accept"
    assert snapshot_target(Control.clean, False) == "reject"


def test_hypothesis_predictions_are_a_frozen_record() -> None:
    hypothesis = Hypothesis(True, {0: True})
    assert hash(hypothesis) == hash(Hypothesis(True, {0: True}))


def test_missing_prediction_and_non_bool_verdict_are_refused() -> None:
    space = Space((Hypothesis(True, {0: True}),))
    with pytest.raises(ValueError):
        host_rule(space, ((1, True),))
    with pytest.raises(ValueError):
        Hypothesis("yes", {0: True})
