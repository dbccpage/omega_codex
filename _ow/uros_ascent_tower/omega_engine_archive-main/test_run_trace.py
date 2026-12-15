"""Lev Landau tests for RunTrace / artifact types (Rust omega_trace twin).

Defects caught:

- empty base dir accepted as TraceConfig
- invalid artifact verdict / timestamp silently accepted
- with_verdict does not set success for PROMOTED
- JSON round-trip drops obstruction fields
- ComparisonLossLedger still rejects negative loss
"""

from __future__ import annotations

import pytest

from omega_trace import (
    BoundarySnapshot,
    ComparisonLossLedger,
    ObstructionDiagnostics,
    OffDiagonalCoherence,
    PerceptionSnapshot,
    RunTrace,
    TraceArtifactId,
    TraceArtifactIdError,
    TraceConfig,
    TraceConfigError,
    TracePaths,
    TracePathsError,
    TraceStage,
    VerdictRecord,
)


def test_trace_config_rejects_empty_base_dir():
    with pytest.raises(TraceConfigError):
        TraceConfig.new(True, False, "")


def test_trace_artifact_id_validation():
    ok = TraceArtifactId.new("t1", "20260731_120000", "ab12", "satisfied")
    assert "uns_t1__satisfied__" in ok.filename_base()
    with pytest.raises(TraceArtifactIdError):
        TraceArtifactId.new("", "20260731_120000", "ab12", "satisfied")
    with pytest.raises(TraceArtifactIdError):
        TraceArtifactId.new("t1", "20260731120000", "ab12", "satisfied")
    with pytest.raises(TraceArtifactIdError):
        TraceArtifactId.new("t1", "20260731_120000", "ab12", "PROMOTED")


def test_trace_paths_extensions():
    TracePaths.new("a.json", "b.md")
    with pytest.raises(TracePathsError):
        TracePaths.new("a.txt", "b.md")
    with pytest.raises(TracePathsError):
        TracePaths.new("a.json", "b.txt")


def test_run_trace_builder_and_verdict_success():
    tr = RunTrace.new("r1", "2026-07-31T00:00:00Z", "unit", "m", "fp", 3, "hi")
    assert tr.success is False
    tr = tr.with_perception(
        PerceptionSnapshot(prompt_class="q", entropy=0.1)
    ).with_verdict(VerdictRecord(verdict="PROMOTED", epistemic_value=1.0))
    assert tr.success is True
    tr2 = RunTrace.new("r2", "t", "n", "m", "f", 0, "").with_verdict(
        VerdictRecord(verdict="FAILED")
    )
    assert tr2.success is False


def test_push_stage_and_obstruction_round_trip():
    tr = RunTrace.new("r1", "t", "n", "m", "f", 1, "x")
    tr.push_stage(
        TraceStage(stage="sieve", code_origin="test", phi_before=1.0, phi_after=0.5)
    )
    diag = ObstructionDiagnostics(
        phi1_pass=True,
        phi1_value=0.0,
        cochain_mean=0.1,
        gamma2=0.2,
        xi_raw=0.3,
        xi_norm=0.4,
        trace_length=2,
    )
    tr = tr.with_obstruction_diagnostics(diag)
    blob = tr.to_dict()
    restored = RunTrace.from_dict(blob)
    assert restored.run_id == "r1"
    assert len(restored.stages) == 1
    assert restored.stages[0].stage == "sieve"
    assert restored.obstruction_diagnostics is not None
    assert restored.obstruction_diagnostics.gamma2 == 0.2
    assert restored.obstruction_diagnostics.phi1_pass is True


def test_boundary_snapshot_round_trip():
    snap = BoundarySnapshot(
        checkpoint="forge",
        purity=0.9,
        entropy_bits=1.1,
        l1_coherence=0.2,
        nonzero_eigenvalues=2,
        total_eigenvalues=4,
        eigenvalue_spectrum=[0.7, 0.3],
        top_coherences=[
            OffDiagonalCoherence("a", "b", 0.1, 0.0, 0.1),
        ],
    )
    tr = RunTrace.new("r", "t", "n", "m", "f", 0, "").with_forge_boundary(snap)
    back = RunTrace.from_dict(tr.to_dict())
    assert back.forge_boundary is not None
    assert back.forge_boundary.checkpoint == "forge"
    assert back.forge_boundary.top_coherences[0].from_label == "a"


def test_mutation_kill_invalid_verdict_must_fail():
    """If TraceArtifactId accepts arbitrary verdicts, this fails."""
    with pytest.raises(TraceArtifactIdError):
        TraceArtifactId.new("t", "d_t", "id", "maybe")


def test_comparison_loss_ledger_still_works():
    led = ComparisonLossLedger()
    led.record_loss(0.5, 0, 1)
    assert led.verify_order()
    assert len(led.deterministic_hash()) == 64
    with pytest.raises(ValueError):
        led.record_loss(-1.0, 0, 1)
