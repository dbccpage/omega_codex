"""Real finite file-boundary controls for canonical IC readers and writers."""

from __future__ import annotations

import hashlib
import importlib
import json

import pytest


class _StopAtHarnessBoundary(RuntimeError):
    pass


def test_retired_live_stress_refuses_without_writes_or_credential_discovery(tmp_path, monkeypatch):
    module = importlib.import_module(
        "omega_engine_prompt_civilization.scripts.run_evolutionary_stress_live"
    )
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("OPENROUTER_API_KEY", "must-not-be-used")
    with pytest.raises(RuntimeError, match="LEGACY_LIVE_RUNNER_RETIRED"):
        module.run_live_evolutionary_stress_test(num_generations=1)
    assert not (tmp_path / "intelligence_community").exists()


@pytest.mark.parametrize(
    "module_name",
    [
        "omega_engine_prompt_civilization.use_cases.integration",
        "anomalon.omega_engine.os.adapters.prompt_civ.integration",
    ],
)
@pytest.mark.parametrize("explicit", [False, True])
def test_integration_reads_two_canonical_agencies_and_preserves_raw_packet_bytes(
    tmp_path, monkeypatch, module_name, explicit
):
    module = importlib.import_module(module_name)
    monkeypatch.chdir(tmp_path)
    source = tmp_path / "separate_source" if explicit else tmp_path / "intelligence_community"
    packet = b'{ "packet_id": "p1", "prompt_id": "observed", "run_id": "r1" }\r\n'
    malformed = b"\xff\r\n"
    fixtures = {
        source / "darpa/woland/prompt_genealogy.jsonl": b'{"fixture":"genealogy"}\n',
        source / "nara/legacy/unified_oe_packets.jsonl": packet + malformed,
        source / "_woland/prompt_genealogy.jsonl": b"{}\n{}\n{}\n",
        source / "unified_oe_packets.jsonl": b"{}\n{}\n{}\n",
    }
    for path, raw in fixtures.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    runner = module.PromptCivIntegrationRunnerV1(
        intelligence_root=source if explicit else None,
        event_log_dir=tmp_path / "events",
        cas_dir=tmp_path / "cas",
    )
    receipt = runner.run_live_integration()
    assert receipt.metadata["genealogy_records_ingested"] == 1
    assert receipt.metadata["packets_ingested"] == receipt.cas_objects_count == 2
    assert receipt.authority_effect == "None"
    events = runner.event_log.get_events()
    assert [event.payload["error_kind"] for event in events] == [None, "MALFORMED_PACKET"]
    for event, raw in zip(events, (packet, malformed), strict=True):
        assert event.payload["raw_digest"] == "sha256:" + hashlib.sha256(raw).hexdigest()
        assert runner.cas.retrieve(event.payload["raw_digest"]) == raw
    assert runner.projection_engine.recover_from_crash()["observed"].pass_count == 0
    assert all(path.read_bytes() == raw for path, raw in fixtures.items())


@pytest.mark.parametrize(
    "challenge",
    ["c023_clifford_tableau_synthesis", "c024_local_clifford_graph_state_equivalence"],
)
@pytest.mark.parametrize("explicit", [False, True])
def test_reference_gate_persists_both_canonical_bundles_and_preserves_collision(
    tmp_path, monkeypatch, challenge, explicit
):
    module = importlib.import_module(
        f"anomalon.omega_engine.pfp.tests.demo_004.c_quantum.{challenge}.governance.woland_gate"
    )
    monkeypatch.setattr(module, "resolve_intelligence_repo_root", lambda: tmp_path)
    source = tmp_path / "separate_source" if explicit else tmp_path / "intelligence_community"
    gate = module.WolandGate(intelligence_root=source if explicit else None)
    arguments = {
        "task_key": "bounded_run",
        "case_results": [{"status": "SOLVED", "checker_pass": True, "phi1": 0, "gamma2": 0}],
        "dda_events": [{"letter": "E", "fixture": "finite"}],
        "accounting": {"provider_calls": 0},
        "claim_hygiene": {"scope": "REFERENCE_SOLVER_SELF_CHECK"},
    }
    result = gate.persist_run(**arguments)
    expected = [
        source / "darpa/woland/runs/bounded_run",
        source / "darpa/symbol_game/runs/bounded_run",
    ]
    before = {}
    for bundle in expected:
        raw_receipt = (bundle / "receipt.json").read_bytes()
        receipt = json.loads(raw_receipt)
        assert receipt["gate_scope"] == "REFERENCE_SOLVER_SELF_CHECK"
        assert receipt["authority_effect"] == "None"
        assert hashlib.sha256(raw_receipt).hexdigest() == result["receipt_sha256"]
        for name, field in [
            ("novella.md", "novella_sha256"),
            ("summary.json", "summary_sha256"),
            ("dda_actions.jsonl", "dda_actions_sha256"),
        ]:
            assert hashlib.sha256((bundle / name).read_bytes()).hexdigest() == receipt[field]
        before.update({p: p.read_bytes() for p in bundle.iterdir()})
    assert {str(p) for p in expected} == {result["woland_run_dir"], result["symbol_game_run_dir"]}
    with pytest.raises(module.RunFolderExistsError):
        gate.persist_run(**arguments, force_clean=True)
    assert all(p.read_bytes() == raw for p, raw in before.items())
    assert not (tmp_path / "_intelligence").exists()
    assert not (source / "_woland").exists()


@pytest.mark.parametrize(
    "challenge",
    ["c023_clifford_tableau_synthesis", "c024_local_clifford_graph_state_equivalence"],
)
@pytest.mark.parametrize("explicit", [False, True])
def test_commit_reveal_entry_persists_under_canonical_repo_root(
    tmp_path, monkeypatch, challenge, explicit
):
    package = f"anomalon.omega_engine.pfp.tests.demo_004.c_quantum.{challenge}.governance"
    gate_module = importlib.import_module(f"{package}.woland_gate")
    runner_module = importlib.import_module(f"{package}.commit_reveal_runner")
    repo_root = tmp_path / "explicit_repo" if explicit else tmp_path / "default_repo"
    monkeypatch.setattr(gate_module, "resolve_intelligence_repo_root", lambda: repo_root)
    runner = runner_module.CommitRevealRunner(
        challenge_root=tmp_path / "challenge",
        intelligence_repo_root=repo_root if explicit else None,
    )
    result = runner.woland_gate.persist_run(
        task_key="bounded_runner_entry",
        case_results=[{"status": "SOLVED", "checker_pass": True, "phi1": 0, "gamma2": 0}],
        dda_events=[{"letter": "E", "fixture": "finite"}],
        accounting={"provider_calls": 0},
        claim_hygiene={"scope": "REFERENCE_SOLVER_SELF_CHECK"},
    )
    expected = {
        repo_root / "intelligence_community/darpa/woland/runs/bounded_runner_entry",
        repo_root / "intelligence_community/darpa/symbol_game/runs/bounded_runner_entry",
    }
    assert {str(path) for path in expected} == {
        result["woland_run_dir"],
        result["symbol_game_run_dir"],
    }
    for path in expected:
        receipt = json.loads((path / "receipt.json").read_bytes())
        assert receipt["gate_scope"] == "REFERENCE_SOLVER_SELF_CHECK"
        assert receipt["authority_effect"] == "None"
    assert not (repo_root / "_intelligence").exists()
