"""Moved pilot fixtures must not prevent unrelated PFP composition."""
import json

import pytest

from omega_engine_pfp.domain.stages.demos import DemoSpec
from omega_engine_pfp.entrypoints.composition_root import (
    build_pfp_controller,
    create_default_demo_runner,
)
from omega_engine_pfp.infrastructure.pilot_runners import challenge_host_control


def test_default_controller_and_unknown_demo_work_without_pilot_corpus():
    controller = build_pfp_controller()
    assert controller.demo_runner is not None
    result = create_default_demo_runner().run_demo(
        DemoSpec(id="unregistered-relocation-control", title="Unknown", seed="fixture")
    )
    assert result.all_passed is False
    assert result.terminal_status == "Refused"


def test_moved_demo_refuses_without_dispatch_or_false_success(monkeypatch):
    # The case chooser retired with the pilot corpus; its seam refuses by name.
    def forbidden(*args, **kwargs):
        pytest.fail("Relocated corpus must not dispatch a worker")

    monkeypatch.setattr(challenge_host_control, "isolated", forbidden)
    result = create_default_demo_runner().run_demo(
        DemoSpec(id="demo_004", title="Moved finite control", seed="fixture")
    )
    assert result.all_passed is False and result.terminal_status == "REFUSED"
    observed = json.loads(result.checks[0].observed)
    assert observed["provider_calls"] == 0
    assert "PILOT_CORPUS_RELOCATED" in observed["result"]["reason"]
    assert result.authority_effect == "None"


def test_unrelated_missing_dependency_is_not_mislabeled_as_relocation(monkeypatch):
    def unrelated(*args):
        raise ModuleNotFoundError("synthetic dependency defect", name="other_dependency")

    monkeypatch.setattr(challenge_host_control, "choose_case", unrelated)
    with pytest.raises(ModuleNotFoundError, match="dependency defect"):
        challenge_host_control.run_demo_004(
            DemoSpec(id="demo_004", title="Dependency control", seed="fixture")
        )
