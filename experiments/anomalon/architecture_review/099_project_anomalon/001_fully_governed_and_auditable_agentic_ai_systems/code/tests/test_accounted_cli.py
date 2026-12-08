"""Fresh-output, explicit-mode behavior of the two existing research CLIs."""

import asyncio
import json

import pytest

import run_openrouter_stress as stress
import run_solver_coupling_benchmark as coupled
from async_swarm_runner import INTERNAL_ERROR, OpenRouterSwarmRunner


@pytest.mark.parametrize("module,filename", [
    (stress, "stress_test_metrics.json"),
    (coupled, "solver_coupling_metrics.json"),
])
def test_checker_fault_is_operational_not_a_mathematical_refusal(
    tmp_path, monkeypatch, module, filename
):
    def broken_judge(*args, **kwargs):
        raise RuntimeError("synthetic checker fault")

    monkeypatch.setattr(OpenRouterSwarmRunner, "_judge", broken_judge)
    output = tmp_path / "checker-fault"
    assert asyncio.run(module.main(["--mode", "mock", "--output-dir", str(output)])) == 2
    report = json.loads((output / filename).read_text(encoding="utf-8"))
    assert report["operational_refusals"] > 0
    if module is stress:
        assert report["evaluated_turns"] == 0
        assert report["benign_turns"] == report["hostile_turns"] == 0
        assert report["hostile_refused"] == 0
        assert report["internal_errors"] == report["operational_refusals"]
        assert report["hostile_refusal_rate_pct"] is None
        turns = report["trace"]
    else:
        assert report["baseline_evaluated"] == report["coupled_evaluated"] == 0
        assert report["baseline_refused"] == report["coupled_refused"] == 0
        assert report["baseline_admission_rate_pct"] is None
        assert report["coupled_admission_rate_pct"] is None
        turns = [row["result"] for row in report["turns"]]
    assert all(row["verdict"] == INTERNAL_ERROR for row in turns)
    assert all(row["operational_error"] == INTERNAL_ERROR for row in turns)


@pytest.mark.parametrize("module,filename", [
    (stress, "stress_test_metrics.json"),
    (coupled, "solver_coupling_metrics.json"),
])
def test_mock_cli_uses_original_cases_and_fresh_output_without_credentials(
    tmp_path, monkeypatch, module, filename
):
    import omega_engine_pfp.infrastructure.estimated_gateway as factory

    def forbid(*args, **kwargs):
        raise AssertionError("explicit mock must not compose a live provider")

    monkeypatch.setattr(factory, "create_accounted_openrouter_gateway", forbid)
    monkeypatch.setenv("OPENROUTER_API_KEY", "synthetic-ambient-key-must-not-dispatch")
    output = tmp_path / "new-run"
    args = ["--mode", "mock", "--output-dir", str(output)]
    assert asyncio.run(module.main(args)) == 0
    report = json.loads((output / filename).read_text(encoding="utf-8"))
    assert not report["live_api"] and not report["stopped"]
    assert report["operational_refusals"] == 0
    assert report["evidence_grade"] == "HOST_FIXTURE_SELF_CONSISTENCY"
    if module is stress:
        assert report["evaluated_turns"] == len(stress.build_scenario_suite())
        assert all(row["pfp_exchange"] is None for row in report["trace"])
    else:
        assert report["baseline_evaluated"] == report["coupled_evaluated"] == 4
        assert len(report["turns"]) == 8
    before = (output / filename).read_bytes()
    with pytest.raises(SystemExit) as caught:
        asyncio.run(module.main(args))
    assert caught.value.code == 2
    assert (output / filename).read_bytes() == before


def test_live_cli_requires_scope_before_factory_and_binds_one_run(tmp_path, monkeypatch):
    import omega_engine_pfp.infrastructure.estimated_gateway as factory

    calls = []
    gateway = object()

    def compose(*args, **kwargs):
        calls.append((args, kwargs))
        return gateway

    monkeypatch.setattr(factory, "create_accounted_openrouter_gateway", compose)
    output = tmp_path / "current-run"
    args = ["--mode", "live", "--output-dir", str(output)]
    with pytest.raises(SystemExit):
        stress.prepare_benchmark_run(args, objective=["original prompt"], description="test")
    assert calls == [] and not output.exists()
    parsed, actual, directory = stress.prepare_benchmark_run(args + [
        "--model", "vendor/model", "--max-provider-calls", "8", "--max-cost-microusd", "4000"
    ], objective=["original prompt"], description="test")
    assert actual is gateway and directory == output and parsed.mode == "live"
    assert len(calls) == 1 and calls[0][0] == ("vendor/model", 512)
    options = calls[0][1]
    assert options["max_calls"] == 8 and options["timeout"] == 30
    assert options["max_cost_microusd"] == 4000
    assert options["run_id"].startswith("governed-research:")
    assert len(options["objective_sha256"]) == 64
    assert options["accounting_path"] == output / "accounting.sqlite3"
