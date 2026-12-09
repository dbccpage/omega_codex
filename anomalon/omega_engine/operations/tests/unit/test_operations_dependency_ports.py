"""Unit, security, and mutation-style tests for operations dependency ports."""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path

from anomalon.omega_engine.operations.domain.rop import Err, Ok, Refusal, Result
from anomalon.omega_engine.operations.infrastructure.packaging import IcMirrorRecoveryEnvironment
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate import ResolvabilityChecker
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate.filesystem_cache import _UNBUILDABLE
from anomalon.omega_engine.operations.use_cases.packaging import sync_cross_host_skills as sync


class StubMeasurer:
    """Deterministic in-memory Lean-target measurement adapter."""

    def __init__(self, targets: Mapping[str, int]) -> None:
        self.targets = targets
        self.calls: list[Path] = []

    def measure(self, repo_root: Path) -> Result[Mapping[str, int], Refusal]:
        self.calls.append(repo_root)
        return Ok(self.targets)


class RefusingMeasurer:
    """Typed failure adapter used to exercise the railway error branch."""

    def measure(self, repo_root: Path) -> Result[Mapping[str, int], Refusal]:
        return Err(
            Refusal(
                code="LEAN_MEASUREMENT_REFUSED",
                message="synthetic refusal",
                locus=str(repo_root),
            )
        )


def _receipt(target: str) -> dict:
    return {"lean": {"target": target, "result": "PASS"}}


def test_resolvability_uses_injected_measurer_once_per_root(tmp_path: Path) -> None:
    _UNBUILDABLE.clear()
    (tmp_path / "lean4").mkdir()
    (tmp_path / "lean4" / "lakefile.lean").write_text(
        "lean_lib BrokenTarget\n",
        encoding="utf-8",
    )
    measurer = StubMeasurer({"BrokenTarget": 1})
    checker = ResolvabilityChecker(measurer)

    first = checker.check(tmp_path, "packet", _receipt("BrokenTarget"))
    second = checker.check(tmp_path, "packet", _receipt("BrokenTarget"))

    assert [finding.kind for finding in first] == ["UNBUILDABLE_TARGET"]
    assert second == first
    assert measurer.calls == [tmp_path]


def test_mutation_removing_broken_target_changes_gate_outcome(tmp_path: Path) -> None:
    """Mutation-style witness: deleting the measured defect must kill the finding."""
    (tmp_path / "lean4").mkdir()
    (tmp_path / "lean4" / "lakefile.lean").write_text(
        "lean_lib BrokenTarget\n",
        encoding="utf-8",
    )
    _UNBUILDABLE.clear()
    baseline = ResolvabilityChecker(StubMeasurer({"BrokenTarget": 1})).check(
        tmp_path,
        "packet",
        _receipt("BrokenTarget"),
    )
    _UNBUILDABLE.clear()
    mutant = ResolvabilityChecker(StubMeasurer({})).check(
        tmp_path,
        "packet",
        _receipt("BrokenTarget"),
    )

    assert [finding.kind for finding in baseline] == ["UNBUILDABLE_TARGET"]
    assert mutant == []


def test_typed_measurement_refusal_becomes_a_finding(tmp_path: Path) -> None:
    _UNBUILDABLE.clear()
    (tmp_path / "lean4").mkdir()
    (tmp_path / "lean4" / "lakefile.lean").write_text(
        "lean_lib Target\n",
        encoding="utf-8",
    )

    findings = ResolvabilityChecker(RefusingMeasurer()).check(
        tmp_path,
        "packet",
        _receipt("Target"),
    )

    assert [finding.kind for finding in findings] == ["LEAN_MEASUREMENT_REFUSED"]
    assert "synthetic refusal" in findings[0].detail


def test_mirror_environment_refuses_parent_traversal(tmp_path: Path) -> None:
    result = IcMirrorRecoveryEnvironment().safe_path(tmp_path, "../outside")

    assert result.is_err
    assert result.unwrap_err().code == "MIRROR_SAFE_PATH_REFUSED"


def test_sync_use_case_refuses_unbound_recovery_factory(tmp_path: Path, capsys) -> None:
    status = sync.main(["--root", str(tmp_path), "--skills", "demo"])

    assert status == 2
    assert "MIRROR_RECOVERY_FACTORY_UNBOUND" in capsys.readouterr().err
