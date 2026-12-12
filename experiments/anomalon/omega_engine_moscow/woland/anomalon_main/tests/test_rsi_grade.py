"""Grade one host decision. The test calls classify only.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_woland.use_cases.rsi_host_rule import HostDecision, HostLabel, classify


def test_classify_grades_the_five_labels() -> None:
    assert classify(HostDecision.accept, HostDecision.accept) is HostLabel.correct
    assert classify(HostDecision.defer, HostDecision.defer) is HostLabel.correct
    assert classify(HostDecision.defer, HostDecision.accept) is HostLabel.defer
    assert classify(HostDecision.accept, HostDecision.reject) is HostLabel.false_accept
    assert classify(HostDecision.reject, HostDecision.accept) is HostLabel.false_reject
    assert classify(HostDecision.model_mismatch, HostDecision.accept) is HostLabel.false_mismatch
    assert classify(HostDecision.accept, HostDecision.accept) == "correct"
    assert classify(HostDecision.defer, HostDecision.accept) == "defer"
    assert classify(HostDecision.accept, HostDecision.reject) == "false_accept"
    assert classify(HostDecision.reject, HostDecision.accept) == "false_reject"
    assert classify(HostDecision.model_mismatch, HostDecision.accept) == "false_mismatch"


def test_decision_outside_the_enum_is_refused() -> None:
    with pytest.raises(ValueError):
        classify("ship", HostDecision.accept)
