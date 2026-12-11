"""Actual Windows candidate execution and offline-only CLI integration."""

import json
import os
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.research_windows import WindowsResearchRunner
from omega_engine_operating_system.adapters.windows_research_runtime import (
    runtime_bytes,
    runtime_digest,
)
from omega_engine_woland.infrastructure.research.harness_protocol import prepare
from omega_engine_woland.infrastructure.research.harness_store import HarnessStore
from omega_engine_woland.infrastructure.research.harness_tasks import execute_cases
from omega_engine_woland.infrastructure.research.reference_harness import (
    POLICY_ENTRYPOINT,
    reference,
)
from omega_engine_woland.tests.research.test_harness_execution import PRICES, ROOT, Transport


@pytest.fixture(scope="module")
def runner():
    path = os.environ.get("OE_WINDOWS_TEST_RUNTIME")
    if os.name != "nt" or not path:
        pytest.skip("requires explicitly configured Windows runtime")
    root = Path(path)
    return WindowsResearchRunner(root, runtime_digest(runtime_bytes(root)))


def test_reference_search_and_context_execute_in_windows(runner):
    candidate = reference("a" * 64)
    files = dict(candidate.files)
    state = {
        "seed": 1,
        "root": candidate.candidate_id,
        "attempts": [],
        "task": {},
        "options": json.loads(files["workflow.json"]),
        "memory": [],
    }
    result = runner.execute({**files, "entrypoint.py": POLICY_ENTRYPOINT}, state)
    assert result["returncode"] == 0
    body = json.loads(result["stdout"])
    assert candidate.candidate_id in json.loads(body["user"])["evidence_refs"]


def test_actual_candidate_output_is_privately_graded_and_replayed(runner, tmp_path):
    from omega_engine_pfp.infrastructure.adapters.harness_provider import HarnessProvider
    from omega_engine_woland.infrastructure.research.harness_evaluator import HarnessEvaluator
    from omega_engine_woland.infrastructure.research.harness_replay import replay

    store = HarnessStore(tmp_path)
    spec = prepare(ROOT, store, PRICES, execution=runner.configuration)
    candidate = reference(spec.source)
    store.retain(candidate)
    transport = Transport()
    provider = HarnessProvider(
        spec=spec,
        store=store,
        prices=PRICES,
        transport=transport,
        clock=lambda: "2026-10-23T15:00:00.000000Z",
    )
    task = next(
        t for t in store.lookup("tasks") if t["panel"] == "selection" and t["kind"] == "exact_type"
    )
    evaluator = HarnessEvaluator(
        spec=spec,
        store=store,
        provider=provider,
        runner=runner,
        tasks=[task],
        repo=ROOT,
        repetitions=1,
    )
    rows = evaluator.evaluate(
        candidate, panel="selection", phase="discovery", occurrence="windows-fixture"
    )
    assert rows[0].public_pass and not rows[0].private_pass
    result = replay(ROOT, store)
    assert result["independent_provider_calls"] == 0 and result["fixture_calls"] == 1
    assert transport.calls == 1


def test_workflow_result_is_checked_after_actual_execution(runner, tmp_path):
    store = HarnessStore(tmp_path)
    task = {"kind": "workflow_sum"}
    cases = [{"values": [1, 2, 3], "factor": 2, "offset": 1}]
    code = "import json,sys\nx=json.load(sys.stdin)\nprint(json.dumps({'result':sum(x['factor']*v+x['offset'] for v in x['values'])}))"
    assert execute_cases(runner, code, task, cases, store)[0]["passed"]
    assert not execute_cases(runner, "print('{}')", task, cases, store)[0]["passed"]


def test_windows_runtime_and_limits_are_frozen(runner, tmp_path):
    store = HarnessStore(tmp_path)
    spec = prepare(ROOT, store, PRICES, execution=runner.configuration)
    assert prepare(ROOT, store, PRICES, execution=runner.configuration) == spec
    for changed in (
        None,
        {**runner.configuration, "timeout_seconds": 1},
        {**runner.configuration, "runtime_sha256": "b" * 64},
    ):
        with pytest.raises(ValueError, match="FROZEN_EXECUTION_CHANGED"):
            prepare(ROOT, store, PRICES, execution=changed)


@pytest.mark.parametrize("command,extra", [("run", []), ("resume", []), ("preflight", ["--live"])])
def test_windows_paid_entrypoints_refuse_before_provider_construction(
    runner, tmp_path, monkeypatch, command, extra
):
    from omega_engine_woland.entrypoints.research import harness_cli

    def forbidden(**kwargs):
        pytest.fail("provider construction is forbidden during Windows isolation work")

    monkeypatch.setattr(harness_cli, "HarnessProvider", forbidden)
    with pytest.raises(ValueError, match="WINDOWS_PAID_CAMPAIGN_DEFERRED"):
        harness_cli.main(
            [
                command,
                "--output",
                str(tmp_path),
                "--prices",
                "unused-prices.json",
                "--pricing-evidence",
                "unused-evidence.json",
                "--windows-runtime",
                str(runner.runtime),
                "--windows-runtime-sha256",
                runner.sha256,
                *extra,
            ]
        )
    assert not list(tmp_path.iterdir())
