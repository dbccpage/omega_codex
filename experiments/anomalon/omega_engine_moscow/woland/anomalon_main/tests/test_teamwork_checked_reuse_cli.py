"""CLI binding regressions with explicit synthetic children and no providers."""

import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_pfp.domain.rewriting.finite_dpo import rule_digest
from omega_engine_woland.entrypoints import checked_reuse_cli
from omega_engine_woland.entrypoints.teamwork_cli import _original_task_outcome
from omega_engine_woland.tests.test_checked_ddc_reuse import (
    encoded,
    sha,
    update_registry,
)
from omega_engine_woland.tests.test_checked_ddc_reuse import (
    registered as registered_recipe,
)
from omega_engine_woland.use_cases.checked_ddc_reuse import _registered_seed_rule
from omega_engine_woland.use_cases.teamwork import TaskCheck, TeamworkObservation


@pytest.fixture
def recipe(tmp_path, request):
    return registered_recipe.__wrapped__(tmp_path, request)


def parsed_recipe(values, tmp_path, *, seed):
    row = json.loads(encoded(values["recipe"]))
    row["target_task"]["seed"] = seed
    row["rule"]["right"]["parts"][0]["attrs"][0][1] = json.dumps(seed)
    row["rule_sha256"] = rule_digest(_registered_seed_rule(
        row["rule"], row["source_task"]["seed"], seed))
    update_registry(values, row)
    premises = tmp_path / "premises.json"
    premises.write_bytes(encoded(values["target_premises"]))
    return SimpleNamespace(registry=values["registry_path"],
        registry_sha256=values["expected_registry_sha256"], recipe_id=values["recipe_id"],
        seed=seed, premises=premises, contract_sha256=values["target_contract_sha256"],
        output=tmp_path / "cli-target.json", receipt=tmp_path / "cli-receipt.json",
        check_command=["synthetic-checker", "{candidate}", "{seed}", "{premises_json}"])


def synthetic_child(values, captures, *, duplicate=False):
    """Replace only this CLI's child adapter; real native readback is unchanged."""
    def invoke(argv, **kwargs):
        assert kwargs == {"shell": False, "check": False, "capture_output": True, "timeout": 60}
        record = values["source_check"](Path(argv[1]), argv[2], json.loads(argv[3]))
        record.pop("output_sha256")
        raw = json.dumps(record).encode("utf-8")
        if duplicate:
            raw = raw.replace(b'"accepted": true', b'"accepted": false, "accepted": true')
        captures.append({"argv": argv, "raw_stdout": raw})
        return SimpleNamespace(returncode=0, stdout=raw, stderr=b"explicit synthetic child")
    return SimpleNamespace(run=invoke)


@pytest.mark.parametrize("seed", [
    "Keep literal {premises_json} in this seed.",
    "Keep literal {candidate}/{contract}/{seed} in this seed.",
])
def test_cli_substitution_does_not_expand_markers_inserted_by_the_seed(recipe, tmp_path, monkeypatch, seed):
    parsed = parsed_recipe(recipe, tmp_path, seed=seed)
    captures = []
    monkeypatch.setattr(checked_reuse_cli, "subprocess", synthetic_child(recipe, captures))
    assert checked_reuse_cli.execute_reuse(parsed) == 0
    assert len(captures) == 2 and captures[-1]["argv"][2] == seed
    receipt = json.loads(parsed.receipt.read_bytes())
    assert receipt["ok"] is True and receipt["provider_calls"] == 0
    assert receipt["result"]["outcome"] == "QUERY_USER_MORE_INFO"
    assert receipt["result"]["mathematical_acceptance"] == "NOT_SOLVED"


def test_duplicate_checker_accepted_keys_refuse_and_preserve_actual_raw_bytes(recipe, tmp_path, monkeypatch):
    parsed = parsed_recipe(recipe, tmp_path, seed="Current explicit target")
    original = recipe["source_candidate"].read_bytes()
    captures = []
    monkeypatch.setattr(checked_reuse_cli, "subprocess", synthetic_child(recipe, captures, duplicate=True))
    assert checked_reuse_cli.execute_reuse(parsed) == 1
    receipt = json.loads(parsed.receipt.read_bytes())
    assert receipt["ok"] is False and receipt["provider_calls"] == 0
    assert len(captures) == len(receipt["checker_captures"]) == 1
    assert b'"accepted": false, "accepted": true' in captures[0]["raw_stdout"]
    assert bytes.fromhex(receipt["checker_captures"][0]["stdout_hex"]) == captures[0]["raw_stdout"]
    assert not parsed.output.exists()
    assert recipe["source_candidate"].read_bytes() == original


def report_for_capture(raw: bytes, *, displayed=None, mutate_capture=False):
    """Unsigned synthetic capture exercises parsing/custody, not process proof."""
    stderr = b"explicit synthetic capture"
    check = TaskCheck(initial_task_id="raw-report-control", source_id="a" * 64,
        checker_id="synthetic-query-checker", command=("synthetic-checker",), exit_status=0,
        output_sha256=sha(raw + b"\n--- stderr ---\n" + stderr), artifacts={})
    capture = {"schema_version": "woland.unsigned-checker-capture.v1",
        "stdout_hex": raw.hex(), "stderr_hex": stderr.hex(), "exit_code": 0,
        "command": list(check.command), "authority_effect": "None", "authenticated": False}
    if mutate_capture:
        capture["stdout_hex"] = b"different bytes".hex()
    observation = TeamworkObservation(action_id="raw-report-action", worker="explicit synthetic capture",
        summary="No child process or provider was executed by this control", check=check,
        metadata={"execution_kind": "host", "checker_capture": capture,
            "stdout": raw.decode("utf-8", errors="replace") if displayed is None else displayed,
            "stderr": stderr.decode()})
    run = SimpleNamespace(observations=(observation,),
        acceptance_check=SimpleNamespace(checker_id=check.checker_id))
    return _original_task_outcome(run)


def query_bytes():
    return encoded({"accepted": True, "outcome": "QUERY_USER_MORE_INFO",
        "mathematical_acceptance": "NOT_SOLVED", "missing_fields": ["object_model"]})


def test_valid_exact_query_capture_remains_an_unsolved_residual():
    result = report_for_capture(query_bytes())
    assert result["outcome"] == "QUERY_USER_MORE_INFO"
    assert result["mathematical_acceptance"] == "NOT_SOLVED"
    assert result["missing_fields"] == ["object_model"]


def test_invalid_utf8_is_not_repaired_by_lossy_stdout_display():
    raw = query_bytes().replace(b'"object_model"', b'"\xff"')
    # The display is valid JSON after replacement, but the original is not UTF-8.
    assert json.loads(raw.decode("utf-8", errors="replace"))["missing_fields"] == ["\ufffd"]
    assert report_for_capture(raw) is None


def test_forged_display_cannot_replace_the_hash_bound_checker_capture():
    assert report_for_capture(query_bytes(), displayed='{"accepted":true}') is None


def test_changed_capture_bytes_cannot_reuse_the_original_taskcheck_hash():
    assert report_for_capture(query_bytes(), mutate_capture=True) is None
