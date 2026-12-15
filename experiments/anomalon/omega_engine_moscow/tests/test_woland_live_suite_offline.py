"""W-RUN offline check for woland_live_suite. No live provider call."""

from __future__ import annotations

import importlib.util
import json
import sys
import urllib.request
from pathlib import Path

import pytest

SUITE_PATH = Path(__file__).resolve().parents[1] / "analyze_routine" / "woland_live_suite.py"


def _load(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"could not load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


suite = _load(SUITE_PATH, "woland_live_suite_under_test")


def _bomb(*_args, **_kwargs):
    raise AssertionError("HTTP call occurred")


def test_offline_missing_fugu_base_url_fails_closed(monkeypatch, tmp_path, capsys):
    monkeypatch.setattr(urllib.request, "urlopen", _bomb)
    monkeypatch.setattr(suite.urllib.request, "urlopen", _bomb)
    monkeypatch.setattr(suite.llm_call.urllib.request, "urlopen", _bomb)

    present = tmp_path / "present.env"
    present.write_text(
        "OPENROUTER_API_KEY=offline-openrouter\nFUGU_API_KEY=offline-fugu\nFUGU_BASE_URL=https://mocks.invalid/v1\n",
        encoding="utf-8",
    )
    code_present = suite.main(["--mode", "offline", "--env-file", str(present)])
    present_out = capsys.readouterr().out
    present_receipt = json.loads(present_out)
    assert code_present == 0
    assert present_receipt["ok"] is True
    assert present_receipt["mock_invocations"] == 2
    assert present_receipt["http_calls"] == 0
    assert present_receipt["provider_dispatches"] == 0
    assert present_receipt["fugu_base"] == "https://mocks.invalid/v1"
    providers = [row["provider"] for row in present_receipt["mock_calls"]]
    assert providers == ["openrouter", "fugu"]
    fugu_payload = present_receipt["mock_calls"][1]["payload"]
    assert fugu_payload["base"] == present_receipt["fugu_base"]
    assert "mocks.invalid" in fugu_payload["base"]

    missing = tmp_path / "missing.env"
    missing.write_text(
        "OPENROUTER_API_KEY=offline-openrouter\nFUGU_API_KEY=offline-fugu\n",
        encoding="utf-8",
    )
    missing_env = suite.llm_call.load_env(missing)
    entry = next(row for row in suite.llm_call.REGISTRY if row[1] == "fugu-ultra-v2.0")
    with pytest.raises(RuntimeError) as shipped:
        suite.llm_call.call(entry, "ping", "", 1, "", missing_env, 1.0)
    code_missing = suite.main(["--mode", "offline", "--env-file", str(missing)])
    missing_out = capsys.readouterr().out
    missing_receipt = json.loads(missing_out)
    assert code_missing != 0
    assert missing_receipt["ok"] is False
    assert missing_receipt["error"] == str(shipped.value)
    assert "FUGU_BASE_URL is not set" in missing_receipt["error"]
    assert missing_receipt["http_calls"] == 0
    assert missing_receipt["transport_calls"] == 0
    assert missing_receipt["mock_invocations"] == 0
    assert missing_receipt["mock_calls"] == []
    assert "://" not in missing_receipt["error"]

    fallback = "https://silent-fallback.invalid/v1"
    code_fallback = suite.main(
        ["--mode", "offline", "--env-file", str(missing), "--fallback-url", fallback]
    )
    fallback_out = capsys.readouterr().out
    fallback_receipt = json.loads(fallback_out)
    assert code_fallback != 0
    assert fallback_receipt["ok"] is False
    assert fallback_receipt["fallback_rejected"] is True
    assert fallback_receipt["error"] == str(shipped.value)
    assert "FUGU_BASE_URL is not set" in fallback_receipt["error"]
    assert fallback not in json.dumps(fallback_receipt)
    assert "silent-fallback.invalid" not in json.dumps(fallback_receipt)
    assert fallback_receipt["mock_invocations"] == 0
    assert fallback_receipt["mock_calls"] == []
    assert fallback_receipt["http_calls"] == 0

    space = suite.run_offline(
        {"FUGU_BASE_URL": "https://mocks.invalid/v1"},
        suite._mock_openrouter,
        suite._mock_fugu,
        fallback_url=" ",
    )
    assert space["ok"] is False
    assert space["fallback_rejected"] is True
    assert space["mock_invocations"] == 0
    assert space["http_calls"] == 0
    assert space["error"] == "silent fallback URL is a failure"

    unsuccessful = suite.run_offline(
        {"FUGU_BASE_URL": "https://mocks.invalid/v1"},
        lambda _payload: {"ok": False, "family": "alpha", "model": "m"},
        lambda _payload: {"ok": True, "family": "beta", "model": "m"},
        fallback_url="",
    )
    assert unsuccessful["ok"] is False
    assert "unsuccessful" in unsuccessful["error"]
    assert unsuccessful["mock_invocations"] == 2
    assert unsuccessful["http_calls"] == 0
    assert unsuccessful["provider_dispatches"] == 0
