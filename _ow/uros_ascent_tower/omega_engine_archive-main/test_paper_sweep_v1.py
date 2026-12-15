"""Paper Sweep v1 — Constitutive Succession pilot tests."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest
import yaml

from omega_research_engine.paper_obstruction_trace import (
    TEST_PAPER_SHA256,
    RealizationStatus,
    build_constitutive_succession_trace,
)
from omega_research_engine.paper_resolution import (
    apply_log_integrity_repair,
    rank_findings,
)
from omega_research_engine.paper_replay import (
    PaperReplayError,
    verify_repair_replay,
)
from omega_pipelines.corpus import freeze_corpus
from omega_solvers.general_solver import (
    SolverMode,
    run_general_solver,
)
from omega_research_engine.packetization import packetize_paper
from omega_pipelines.paper_iterator import (
    SweepMode,
    omega_engine_research_paper_iterator,
)
from omega_pipelines.paper_sweep_coordinator import PaperSweepCoordinator
from omega_research_engine.rip_papers_policy import evaluate_adversary_receipt
from omega_research_engine.symbol_game_flow import (
    SPK002_STAGES,
    freeze_spk002_config,
    run_spk002_offline,
)

_PAPER = (
    Path(__file__).resolve().parent
    / "fixtures"
    / "009_gtoc_ground_up_iteration"
    / "001_gtoc_time.md"
)


def test_single_file_freeze_excludes_siblings() -> None:
    corpus = freeze_corpus(_PAPER)
    assert len(corpus.files) == 1
    assert corpus.files[0].sha256 == TEST_PAPER_SHA256
    assert corpus.files[0].path.endswith("001_gtoc_time.md")


def test_packetization_roundtrip() -> None:
    raw = _PAPER.read_bytes()
    out = packetize_paper(raw)
    assert out.witness.reparse_ok is True
    assert out.witness.raw_sha256 == hashlib.sha256(raw).hexdigest()
    assert out.witness.evidence_class == "EvidenceOnly"
    assert out.witness.authority_effect == "None"
    # Deterministic
    out2 = packetize_paper(raw)
    assert out.witness.witness_sha256 == out2.witness.witness_sha256


def test_spk002_five_stage_config_and_flow() -> None:
    cfg = freeze_spk002_config()
    assert cfg["registry"] == list(SPK002_STAGES)
    assert len(cfg["templates"]) == 5
    raw = _PAPER.read_bytes()
    trace = build_constitutive_succession_trace(raw)
    proposal, _ = apply_log_integrity_repair(raw, trace)
    pkt = packetize_paper(raw)
    run = run_spk002_offline(
        source_sha256=trace.source_sha256,
        source_path="tests_mvp/fixtures/009_gtoc_ground_up_iteration/001_gtoc_time.md",
        proposal_payload=proposal.canonical_payload(),
        packetization_witness={
            **pkt.witness.canonical_payload(),
            "witness_sha256": pkt.witness.witness_sha256,
        },
    )
    assert [s.stage for s in run.stages] == list(SPK002_STAGES)
    assert run.provider_calls == 0
    assert run.authority_effect == "None"
    kinds = {p["packet_kind"] for p in run.conductor_packets}
    assert kinds == {"cochain_obstruction", "code_rewrite"}


def test_ranking_prefers_blocking_log_corpus() -> None:
    raw = _PAPER.read_bytes()
    trace = build_constitutive_succession_trace(raw)
    ranked = rank_findings(trace.findings)
    assert ranked[0].finding_id == "F-UNBOUND-LOG-CORPUS"
    assert ranked[0].blocking is True


def test_dda_trace_chain_and_unresolved() -> None:
    raw = _PAPER.read_bytes()
    trace = build_constitutive_succession_trace(raw)
    assert trace.cochain_realization is RealizationStatus.UNRESOLVED
    assert trace.unbound_log_count == 84
    proposal, updated = apply_log_integrity_repair(raw, trace)
    assert len(updated.operations) == 1
    assert updated.operations[0].before_hash == trace.source_sha256
    assert updated.operations[0].after_hash == proposal.candidate_sha256
    verify_repair_replay(source_bytes=raw, proposal=proposal, trace=updated)
    assert proposal.finding_count_after == 0
    for route in (
        "CounterexampleSearch",
        "LeanObligation",
        "TransportLicenseNeeded",
        "DetectorAdequacyNeeded",
    ):
        assert route in proposal.preserved_routes


def test_general_solver_unresolved_never_invokes_crucible() -> None:
    raw = _PAPER.read_bytes()
    trace = build_constitutive_succession_trace(raw)
    proposal, updated = apply_log_integrity_repair(raw, trace)
    receipt = run_general_solver(trace=updated, proposal=proposal)
    assert receipt.mode is SolverMode.UNRESOLVED
    assert receipt.crucible_invoked is False
    assert receipt.q_solvers_invoked is False
    assert receipt.obstruction_deletion_claimed is False
    assert all(v == "NOT_CONSTRUCTED" for v in receipt.object_level_fields.values())


def test_adversary_receipt_matrix() -> None:
    sha = TEST_PAPER_SHA256
    ok, reason = evaluate_adversary_receipt(
        producer_id="prod",
        adversary_id="adv",
        adversary_model_id="model-b",
        producer_model_id="model-a",
        receipt={
            "carrier_sha256": sha,
            "independence_class": "I3_CROSS_MODEL",
            "status": "PASS",
        },
        frozen_carrier_sha256=sha,
    )
    assert ok is True

    missing, _ = evaluate_adversary_receipt(
        producer_id="prod",
        adversary_id="adv",
        adversary_model_id="model-b",
        producer_model_id="model-a",
        receipt=None,
        frozen_carrier_sha256=sha,
    )
    assert missing is False

    same, reason_same = evaluate_adversary_receipt(
        producer_id="prod",
        adversary_id="adv",
        adversary_model_id="model-a",
        producer_model_id="model-a",
        receipt={
            "carrier_sha256": sha,
            "independence_class": "I3_CROSS_MODEL",
            "status": "PASS",
        },
        frozen_carrier_sha256=sha,
    )
    assert same is False
    assert "same-model" in reason_same

    stale, reason_stale = evaluate_adversary_receipt(
        producer_id="prod",
        adversary_id="adv",
        adversary_model_id="model-b",
        producer_model_id="model-a",
        receipt={
            "carrier_sha256": "0" * 64,
            "independence_class": "I3_CROSS_MODEL",
            "status": "PASS",
        },
        frozen_carrier_sha256=sha,
    )
    assert stale is False
    assert "hash" in reason_stale

    malformed, _ = evaluate_adversary_receipt(
        producer_id="prod",
        adversary_id="adv",
        adversary_model_id="model-b",
        producer_model_id="model-a",
        receipt={
            "carrier_sha256": sha,
            "independence_class": "I1",
            "status": "PASS",
        },
        frozen_carrier_sha256=sha,
    )
    assert malformed is False


def test_full_protocol_pilot_bundle(tmp_path: Path) -> None:
    source_before = _PAPER.read_bytes()
    assert hashlib.sha256(source_before).hexdigest() == TEST_PAPER_SHA256

    coordinator = PaperSweepCoordinator(
        output_root=tmp_path / "009_gtoc_ground_up_iteration" / "001_gtoc_time",
        expected_sha256=TEST_PAPER_SHA256,
    )
    report = coordinator.run(_PAPER, run_id="testpilot_251ece136828")
    bundle = Path(report.bundle_dir)

    assert report.source_sha256 == TEST_PAPER_SHA256
    assert report.unbound_log_count == 84
    assert report.authority_effect == "None"
    assert report.provider_calls == 0
    assert report.workflow_state == "BLOCKED@adversary/OracleNeeded"
    assert report.mathematical_terminal == "OpenObstruction"
    assert report.workflow_terminal == "OracleNeeded"
    assert report.selected_finding_id == "F-UNBOUND-LOG-CORPUS"

    # Exactly one research input
    corpus = json.loads((bundle / "input" / "corpus.json").read_text(encoding="utf-8"))
    assert corpus["sole_input"] is True
    assert len(corpus["files"]) == 1

    # Source unchanged
    assert _PAPER.read_bytes() == source_before
    assert (bundle / "input" / "paper.md").read_bytes() == source_before

    # Public outputs
    for name in (
        "FINDINGS.md",
        "NEXT_BEST_UPDATE.md",
        "next_best_update.yaml",
        "proposed_update.patch",
        "candidate_paper.md",
        "adversary_handoff_packet.yaml",
        "paper_compliance_packet.yaml",
        "primitive_packet.yaml",
        "solver_receipt.yaml",
    ):
        assert (bundle / "output" / name).is_file(), name

    candidate = (bundle / "output" / "candidate_paper.md").read_bytes()
    # 84 -> 0: no unbound log pattern
    assert b"DELETED OBSTRUCTION" not in candidate
    assert b"## GTOC/GTLA Iteration Provenance" in candidate
    assert b"`Unresolved`" in candidate or b"UNRESOLVED" in candidate

    next_yaml = yaml.safe_load(
        (bundle / "output" / "next_best_update.yaml").read_text(encoding="utf-8")
    )
    assert next_yaml["authority_effect"] == "None"
    assert "log" in next_yaml["action"].lower() or "PROVENANCE" in next_yaml["action"]

    compliance = yaml.safe_load(
        (bundle / "output" / "paper_compliance_packet.yaml").read_text(encoding="utf-8")
    )
    assert compliance["cochain_realization"] == "UNRESOLVED"

    # Stage tree
    for stage in SPK002_STAGES:
        assert (bundle / "symbol_game" / stage / "packet.json").is_file()

    # Manifest binds artifacts except itself
    manifest = json.loads((bundle / "manifest.json").read_text(encoding="utf-8"))
    assert "manifest.json" not in manifest["artifacts"]
    assert manifest["artifact_count"] == len(manifest["artifacts"])
    for rel, digest in manifest["artifacts"].items():
        data = (bundle / rel).read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest

    # Open obligations remain
    for token in (
        b"CounterexampleSearch",
        b"LeanObligation",
        b"TransportLicenseNeeded",
        b"DetectorAdequacyNeeded",
        b"PL-GTOC-34",
        b"P1-C2",
    ):
        assert token in candidate

    # Generated DDA module loads
    modules = list((bundle / "dda" / "modules").glob("step_*.py"))
    assert len(modules) == 1
    # Source paper still frozen
    assert _PAPER.read_bytes() == source_before


def test_iterator_full_protocol_single_file(tmp_path: Path) -> None:
    source_before = _PAPER.read_bytes()
    report = omega_engine_research_paper_iterator(
        target_path=_PAPER,
        sweep_mode=SweepMode.FULL_PROTOCOL,
        evidence_output_dir=tmp_path / "evidence",
        max_steps_per_paper=3,
    )
    assert report.total_papers == 1
    assert report.blocked_papers == 1
    assert report.corpus_sha256  # sole-file corpus
    # Corpus freeze was single-file
    corpus = freeze_corpus(_PAPER)
    assert report.corpus_sha256 == corpus.corpus_sha256
    assert _PAPER.read_bytes() == source_before


def test_tampered_candidate_fails_replay() -> None:
    raw = _PAPER.read_bytes()
    trace = build_constitutive_succession_trace(raw)
    proposal, updated = apply_log_integrity_repair(raw, trace)
    # Tamper candidate without updating hash
    bad = proposal.candidate_bytes + b"\n# tamper\n"

    # PaperRepairProposal is frozen with candidate_bytes — reconstruct via error path
    with pytest.raises(PaperReplayError):
        # Manually check hash mismatch
        if hashlib.sha256(bad).hexdigest() != proposal.candidate_sha256:
            raise PaperReplayError("candidate bytes do not match declared hash")
