"""The public CLI distinguishes a controlled refusal from failed execution."""
import importlib
import json
from pathlib import Path

import pytest

CLI = importlib.import_module(f"{Path(__file__).resolve().parents[1].name}.entrypoints.cli.pfp")


def test_unavailable_offline_seed_witness_returns_failure(capsys):
    assert CLI.main(["run-seed", "DEMO_07", "--stages", "5"]) == 2
    result = json.loads(capsys.readouterr().out)
    assert result["status"] == "REFUSED"
    assert result["provider_calls"] == 0


def live_args(tmp_path):
    return ["run-seed", "DEMO-N02", "--stages", "1", "--model", "vendor/model",
            "--output", str(tmp_path / "run"), "--max-provider-calls", "1",
            "--max-output-tokens", "512", "--max-estimated-cost-microusd", "1000"]


@pytest.mark.parametrize("flag,value", [
    ("--max-provider-calls", "0"), ("--max-output-tokens", "3001"),
    ("--max-estimated-cost-microusd", "0"), ("--timeout", "nan"),
])
def test_invalid_live_limits_refuse_before_credentials_or_output(tmp_path, monkeypatch, capsys, flag, value):
    from omega_engine_pfp.infrastructure import estimated_gateway

    monkeypatch.setattr(estimated_gateway, "create_accounted_openrouter_gateway",
                        lambda *a, **kw: pytest.fail("invalid input reached credentials"))
    args = live_args(tmp_path)
    if flag in args:
        args[args.index(flag) + 1] = value
    else:
        args += [flag, value]
    assert CLI.main(args) == 2
    assert json.loads(capsys.readouterr().out)["provider_calls"] == 0
    assert not (tmp_path / "run").exists()
