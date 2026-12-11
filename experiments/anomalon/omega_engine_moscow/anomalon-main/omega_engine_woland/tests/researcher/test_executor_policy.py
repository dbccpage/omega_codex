"""Retired research dispatch must not construct its old live transport."""

import json

from omega_engine_woland.entrypoints import researcher_cli


def test_research_dispatch_refuses_before_loading_or_constructing_transport(tmp_path, monkeypatch, capsys):
    def unexpected_load(_path):
        raise AssertionError("retired dispatch read provider configuration")

    monkeypatch.setattr(researcher_cli, "_load", unexpected_load)
    result = researcher_cli.main([
        "--repo-root", str(tmp_path), "dispatch", "--run-id", "old-run",
        "--stage", "1", "--request-file", "unused.json", "--prices-file", "unused-prices.json",
        "--ceiling-microusd", "100", "--token-bound", "100", "--at-utc", "2026-10-12T12:00:00Z",
    ])
    assert result == 2
    error = json.loads(capsys.readouterr().out)["error"]
    assert error["code"] == "RESEARCH_EXECUTOR_RETIRED"
    assert "submit" in error["message"] and "OpenRouter" in error["message"]
