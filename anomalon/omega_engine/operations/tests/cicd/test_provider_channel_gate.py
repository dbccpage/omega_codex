"""Tests for the provider channel census (wo_004 STORY-003, STORY-004). AuthorityEffect: None."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import pr_fast_gate
from anomalon.omega_engine.operations.use_cases.cicd import provider_channel_gate as gate
from omega_engine_woland.tests.providers import test_single_openrouter_call_site as call_site


def _git(root: Path, *args: str) -> None:
    subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
        cwd=root, check=True, capture_output=True,
    )


@pytest.fixture()
def repo(tmp_path: Path) -> Path:
    _git(tmp_path, "init", "-q")
    for name in ("a.py", "b.py", "c.py"):
        (tmp_path / "scripts").mkdir(exist_ok=True)
        (tmp_path / "scripts" / name).write_text("import anthropic\n", encoding="utf-8")
    contract = {
        "schema": gate.SCHEMA,
        "authority_effect": "None",
        "files": {
            f"scripts/{name}": {
                "kinds": {"sdk:anthropic": 1},
                "class": "OUTSIDE_WOLAND_SCRIPT",
                "reason": "fixture",
            }
            for name in ("a.py", "b.py", "c.py")
        },
    }
    path = tmp_path / gate.CONTRACT_REL
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps(contract, indent=2) + "\n", encoding="utf-8")
    _git(tmp_path, "add", "-A")
    return tmp_path


def _contract(repo: Path) -> dict:
    return json.loads((repo / gate.CONTRACT_REL).read_text(encoding="utf-8"))


def _write_contract(repo: Path, contract: dict) -> None:
    (repo / gate.CONTRACT_REL).write_text(json.dumps(contract, indent=2) + "\n", encoding="utf-8")


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("import anthropic\n", {"sdk:anthropic": 1}),
        ("from openai import OpenAI\n", {"sdk:openai": 1}),
        ("import google.genai as g\n", {"sdk:google.genai": 1}),
        ("from urllib import request\n", {"raw:urllib.request": 1}),
        ("import http.client\n", {"raw:http.client": 1}),
        ("URL = 'https://api.anthropic.com/v1/messages'\n", {"host:api.anthropic.com": 1}),
        ("# import anthropic\nx = 'anthropic'\n", {}),
        ("import anthropicx\nfrom . import openai\nimport urllib.parse\n", {}),
        ("from anthropic.types import Message\nimport anthropic, openai\n",
         {"sdk:anthropic": 2, "sdk:openai": 1}),
    ],
)
def test_counts_provider_uses(source: str, expected: dict[str, int]) -> None:
    assert gate.count_uses(source) == expected


def test_the_three_pinned_scripts_pass(repo: Path) -> None:
    assert gate.main(["--repo-root", str(repo)]) == 0


def test_a_fourth_direct_import_fails_naming_the_file(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (repo / "scripts" / "d.py").write_text("import anthropic\n", encoding="utf-8")
    _git(repo, "add", "scripts/d.py")
    assert gate.main(["--repo-root", str(repo)]) == 1
    assert "NEW_CHANNEL scripts/d.py sdk:anthropic (found 1, pinned 0)" in capsys.readouterr().out


def test_a_raised_count_fails(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (repo / "scripts" / "a.py").write_text("import anthropic\nimport openai\n", encoding="utf-8")
    _git(repo, "add", "scripts/a.py")
    assert gate.main(["--repo-root", str(repo)]) == 1
    assert "NEW_CHANNEL scripts/a.py sdk:openai (found 1, pinned 0)" in capsys.readouterr().out


def test_a_removed_use_is_stale_until_the_pin_shrinks(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (repo / "scripts" / "c.py").write_text("print('no provider')\n", encoding="utf-8")
    _git(repo, "add", "scripts/c.py")
    assert gate.main(["--repo-root", str(repo)]) == 1
    assert "STALE_CHANNEL scripts/c.py sdk:anthropic (found 0, pinned 1)" in capsys.readouterr().out
    assert gate.main(["--repo-root", str(repo), "--shrink"]) == 0
    assert "scripts/c.py" not in _contract(repo)["files"]
    assert gate.main(["--repo-root", str(repo)]) == 0


def test_shrink_never_raises_a_count_nor_adds_a_file(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (repo / "scripts" / "a.py").write_text("import anthropic\nimport anthropic\n", encoding="utf-8")
    (repo / "scripts" / "d.py").write_text("import openai\n", encoding="utf-8")
    _git(repo, "add", "-A")
    before = _contract(repo)
    assert gate.main(["--repo-root", str(repo), "--shrink"]) == 1
    out = capsys.readouterr().out
    assert _contract(repo) == before
    assert "NEW_CHANNEL scripts/a.py sdk:anthropic (found 2, pinned 1)" in out
    assert "NEW_CHANNEL scripts/d.py sdk:openai (found 1, pinned 0)" in out


def test_an_entry_without_class_or_reason_is_malformed(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    contract = _contract(repo)
    del contract["files"]["scripts/a.py"]["reason"]
    contract["files"]["scripts/b.py"]["class"] = "TRUSTED"
    _write_contract(repo, contract)
    assert gate.main(["--repo-root", str(repo)]) == 1
    out = capsys.readouterr().out
    assert "ENTRY_MALFORMED scripts/a.py" in out
    assert "ENTRY_MALFORMED scripts/b.py" in out
    assert "scripts/c.py" not in out


def test_a_file_that_does_not_parse_is_a_finding(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (repo / "scripts" / "e.py").write_text("def broken(:\n", encoding="utf-8")
    _git(repo, "add", "scripts/e.py")
    assert gate.main(["--repo-root", str(repo)]) == 1
    assert "UNPARSEABLE scripts/e.py" in capsys.readouterr().out


def test_a_hand_widened_contract_fails_against_base(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _git(repo, "commit", "-q", "-m", "base")
    (repo / "scripts" / "d.py").write_text("import anthropic\n", encoding="utf-8")
    _git(repo, "add", "scripts/d.py")
    contract = _contract(repo)
    contract["files"]["scripts/d.py"] = {
        "kinds": {"sdk:anthropic": 1}, "class": "OUTSIDE_WOLAND_SCRIPT", "reason": "hand-added"
    }
    _write_contract(repo, contract)
    assert gate.main(["--repo-root", str(repo)]) == 0
    assert gate.main(["--repo-root", str(repo), "--base", "HEAD"]) == 1
    assert "CHANNEL_WIDENED scripts/d.py sdk:anthropic (base 0, now 1)" in capsys.readouterr().out
    assert gate.main(["--repo-root", str(repo), "--base", "HEAD", "--approve-widening"]) == 0


def test_a_contract_with_the_wrong_schema_is_a_usage_error(repo: Path) -> None:
    contract = _contract(repo)
    contract["schema"] = "omega.provider_channel_contract.v0"
    _write_contract(repo, contract)
    assert gate.main(["--repo-root", str(repo)]) == 2


def test_the_repository_matches_its_contract() -> None:
    root = Path(__file__).resolve().parents[3]
    assert gate.main(["--repo-root", str(root)]) == 0


def test_the_repository_contract_pins_the_three_sdk_scripts_as_allowlisted() -> None:
    root = Path(__file__).resolve().parents[3]
    files = gate.load_contract(root)["files"]
    for path in ("scripts/run_anthropic_prompt.py", "scripts/run_mub6_coordinator.py",
                 "scripts/run_quantum_rsi_coordinator.py"):
        assert files[path]["kinds"] == {"sdk:anthropic": 1}
        assert files[path]["class"] == "OUTSIDE_WOLAND_SCRIPT"
        assert "D-wo_004-2" in files[path]["reason"]


def test_fast_gate_runs_the_provider_channel_census(repo: Path) -> None:
    _git(repo, "commit", "-q", "-m", "base")
    _git(repo, "branch", "-M", "main")
    assert pr_fast_gate.check_provider_channel(repo, "main").status == "PASS"
    (repo / "scripts" / "d.py").write_text("import openai\n", encoding="utf-8")
    _git(repo, "add", "scripts/d.py")
    result = pr_fast_gate.check_provider_channel(repo, "main")
    assert result.status == "FAIL"
    assert any("NEW_CHANNEL scripts/d.py sdk:openai" in line for line in result.details)


@pytest.mark.parametrize(
    ("extra_source", "expected"),
    [
        ("import requests", "HTTP_CLIENT"),
        (f"endpoint = {('openrouter' + '.ai')!r}", "URL_LITERAL"),
    ],
)
def test_single_call_site_scan_covers_census_module(tmp_path, monkeypatch, extra_source, expected):
    census = Path(gate.__file__)
    rel = census.relative_to(call_site.REPO).as_posix()
    replica = tmp_path / rel
    replica.parent.mkdir(parents=True)
    source = census.read_text(encoding="utf-8")
    replica.write_text(source, encoding="utf-8")
    monkeypatch.setattr(call_site, "REPO", tmp_path)
    monkeypatch.setattr(call_site, "_tracked_python", lambda: [rel])

    assert call_site.offenders() == {}
    replica.write_text(source + "\n" + extra_source + "\n", encoding="utf-8")
    assert call_site.offenders() == {rel: [expected]}


def test_openrouter_host_still_counts_as_a_provider_channel():
    host = "openrouter" + ".ai"
    assert gate.count_uses(f"endpoint = {host!r}") == {f"host:{host}": 1}
