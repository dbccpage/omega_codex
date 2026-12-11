"""Demo 004 must report checker outcomes, never a synthetic suite PASS."""

import pytest

from omega_engine_pfp.domain.stages.demos import DemoSpec
from omega_engine_pfp.infrastructure.pilot_runners import (
    challenge_host_control as runner_004,
)


def spec(**expectations):
    return DemoSpec(id="demo_004", title="Finite control", seed="C039", expectations=expectations)


@pytest.mark.parametrize(
    "expectations",
    [
        {"challenge_id": "missing"},
        {"ordinal": "-1"},
        {"ordinal": "oops"},
        {"split": "invalid"},
    ],
)
def test_bad_selection_never_dispatches(monkeypatch, expectations):
    def unexpected(*args, **kwargs):
        pytest.fail("Invalid selection dispatched a worker")

    monkeypatch.setattr(runner_004, "isolated", unexpected)
    assert not runner_004.run_demo_004(spec(**expectations)).all_passed
