"""Failure boundaries for fresh Lean evidence. AuthorityEffect: None."""

from __future__ import annotations

import json
from pathlib import Path
from subprocess import CompletedProcess

import pytest

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    ContextRefusal,
)
from omega_engine_pfp.infrastructure.level_engine.host import lean_audit, lean_build
from omega_engine_pfp.infrastructure.level_engine.context import LevelEngineContext


def _log(found: dict[str, tuple[str, ...]]) -> str:
    """A Lean ``#print axioms`` log naming each declaration's axioms."""
    return "".join(f"'{name}' depends on axioms: [{', '.join(axioms)}]\n" if axioms
                   else f"'{name}' does not depend on any axioms\n" for name, axioms in found.items())


@pytest.fixture
def lean_context(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> LevelEngineContext:
    repository = tmp_path / "repository"
    lean_root = repository / "lean4"
    certificates = lean_root / "research_programs" / "level_engine"
    certificates.mkdir(parents=True)
    (lean_root / "ExactRat").mkdir()
    (lean_root / "lean-toolchain").write_text(lean_build.PINNED_TOOLCHAIN + "\n", encoding="ascii")
    (lean_root / "lakefile.lean").write_text("import Lake\n", encoding="ascii")
    (lean_root / "ExactRat.lean").write_text("import Init\n", encoding="ascii")
    (certificates / "AxiomReport.lean").write_text("#print axioms Fixture.checked\n", encoding="ascii")
    (certificates / "axioms.txt").write_bytes(b"Fixture.checked: (none)\n")
    context = LevelEngineContext(tmp_path / "runtime", tmp_path / "evidence", tmp_path / "governance",
                                 repository_root=repository, lean_root=certificates)
    monkeypatch.setattr(lean_build, "current_context", lambda: context)
    monkeypatch.setattr(lean_audit, "current_context", lambda: context)
    return context


def test_workspace_accepts_selected_release(lean_context: LevelEngineContext) -> None:
    root = lean_build.workspace()
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="ascii")
    assert lean_build.workspace() == root


@pytest.mark.parametrize("toolchain", [
    "leanprover/lean4:v4.34.0",
    "leanprover/lean4:v4.35.0-rc1",
    "leanprover/lean4:v4.50.0",
])
def test_build_refuses_other_toolchains_before_lean_runs(
    lean_context: LevelEngineContext, monkeypatch: pytest.MonkeyPatch, toolchain: str,
) -> None:
    root = lean_build.workspace()
    (root / "lean-toolchain").write_text(toolchain + "\n", encoding="ascii")
    monkeypatch.setattr(lean_build, "run_lean", lambda *_: pytest.fail("unselected toolchains must not compile"))
    with pytest.raises(ContextRefusal) as refusal:
        lean_build.main([])
    assert refusal.value.code == "LEAN_TOOLCHAIN_MISMATCH"
    assert not lean_context.current_path("lean/build_receipt.json").exists()


def test_audit_refuses_previous_release_receipt_before_lean_runs(
    lean_context: LevelEngineContext, monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = lean_build.workspace()
    lean_build.write_receipt("lean/build_receipt.json", {
        "returncode": 0, "sources_stable": True, "toolchain": "leanprover/lean4:v4.34.0",
        "sources": lean_build.source_hashes(root),
    })
    monkeypatch.setattr(lean_audit, "run_lean", lambda *_: pytest.fail("previous-release receipts must not be audited"))
    with pytest.raises(ContextRefusal) as refusal:
        lean_audit.collect()
    assert refusal.value.code == "LEAN_BUILD_STALE"


def test_changed_source_refuses_cached_build_before_lean_runs(lean_context: LevelEngineContext,
                                                              monkeypatch: pytest.MonkeyPatch) -> None:
    root = lean_build.workspace()
    lean_build.write_receipt("lean/build_receipt.json", {
        "returncode": 0, "sources_stable": True, "toolchain": lean_build.PINNED_TOOLCHAIN,
        "sources": lean_build.source_hashes(root),
    })
    lean_context.lean_path("AxiomReport.lean").write_text("#print axioms Changed.unchecked\n", encoding="ascii")
    monkeypatch.setattr(lean_audit, "run_lean", lambda *_: pytest.fail("stale sources must not be audited"))
    with pytest.raises(ContextRefusal) as refusal:
        lean_audit.collect()
    assert refusal.value.code == "LEAN_BUILD_STALE"


def test_missing_build_is_an_explicit_refusal(lean_context: LevelEngineContext) -> None:
    with pytest.raises(ContextRefusal) as refusal:
        lean_audit.collect()
    assert refusal.value.code == "LEAN_BUILD_REQUIRED"


@pytest.mark.parametrize("axiom", ["sorryAx", "Injected.trust_me"])
def test_write_never_promotes_disallowed_axioms(lean_context: LevelEngineContext,
                                               monkeypatch: pytest.MonkeyPatch, axiom: str) -> None:
    original = lean_context.lean_path("axioms.txt").read_bytes()
    sources = lean_build.source_hashes(lean_build.workspace())
    monkeypatch.setattr(lean_audit, "collect", lambda: (0, _log({"Fixture.checked": (axiom,)}), sources))
    monkeypatch.setattr(lean_audit, "reported", lambda: ["Fixture.checked"])
    assert lean_audit.main(["--write"]) == 1
    assert lean_context.lean_path("axioms.txt").read_bytes() == original
    receipt = json.loads(lean_context.current_path("lean/axiom_audit_receipt.json").read_text())
    assert receipt["outside_policy"] == {"Fixture.checked": [axiom]}
    assert receipt["returncode"] == 1


@pytest.mark.parametrize("axioms", [
    ("Classical.choice",),
    ("Classical.choice", "Quot.sound", "propext"),
])
def test_write_accepts_standard_foundations_including_choice(
    lean_context: LevelEngineContext, monkeypatch: pytest.MonkeyPatch, axioms: tuple[str, ...],
) -> None:
    sources = lean_build.source_hashes(lean_build.workspace())
    lean_build.write_receipt("lean/build_receipt.json", {
        "returncode": 0, "sources_stable": True, "toolchain": lean_build.PINNED_TOOLCHAIN,
        "sources": sources,
    })
    monkeypatch.setattr(lean_audit, "collect", lambda: (0, _log({"Fixture.checked": axioms}), sources))
    monkeypatch.setattr(lean_audit, "reported", lambda: ["Fixture.checked"])
    assert lean_audit.main(["--write"]) == 0
    receipt = json.loads(lean_context.current_path("lean/axiom_audit_receipt.json").read_text(encoding="utf-8"))
    assert receipt["outside_policy"] == {}
    assert set(receipt["policy"]) == {"Classical.choice", "Quot.sound", "propext"}
    expected = f"Fixture.checked: {', '.join(sorted(axioms))}\n".encode("ascii")
    assert lean_context.lean_path("axioms.txt").read_bytes() == expected


def test_write_never_promotes_incomplete_census(lean_context: LevelEngineContext,
                                              monkeypatch: pytest.MonkeyPatch) -> None:
    original = lean_context.lean_path("axioms.txt").read_bytes()
    sources = lean_build.source_hashes(lean_build.workspace())
    monkeypatch.setattr(lean_audit, "collect", lambda: (0, _log({}), sources))
    monkeypatch.setattr(lean_audit, "reported", lambda: ["Fixture.checked"])
    assert lean_audit.main(["--write"]) == 1
    assert lean_context.lean_path("axioms.txt").read_bytes() == original


def test_build_requires_explicit_repository(lean_context: LevelEngineContext,
                                            monkeypatch: pytest.MonkeyPatch) -> None:
    context = LevelEngineContext(lean_context.runtime_root, lean_context.evidence_root, lean_context.governance_root)
    monkeypatch.setattr(lean_build, "current_context", lambda: context)
    with pytest.raises(ContextRefusal) as refusal:
        lean_build.main([])
    assert refusal.value.code == "LEAN_BUILD_REPOSITORY_REQUIRED"


@pytest.mark.parametrize("arguments", [[], ["--write"]])
def test_post_collect_source_change_never_publishes_success(
    lean_context: LevelEngineContext, monkeypatch: pytest.MonkeyPatch, arguments: list[str],
) -> None:
    source = lean_context.lean_path("Fixture.lean")
    source.write_text("theorem Fixture.checked : True := True.intro\n", encoding="ascii")
    sources = lean_build.source_hashes(lean_build.workspace())
    lean_build.write_receipt("lean/build_receipt.json", {
        "returncode": 0, "sources_stable": True, "toolchain": lean_build.PINNED_TOOLCHAIN,
        "sources": sources,
    })
    observed = []

    def run_lean(arguments, root):
        observed.append(lean_build.source_hashes(root))
        return CompletedProcess(arguments, 0, "'Fixture.checked' does not depend on any axioms\n", "")

    def changed_census():
        source.write_text("theorem Fixture.checked : False := by sorry\n", encoding="ascii")
        return ["Fixture.checked"]

    monkeypatch.setattr(lean_audit, "run_lean", run_lean)
    monkeypatch.setattr(lean_audit, "reported", changed_census)
    original_report = lean_context.lean_path("axioms.txt").read_bytes()
    with pytest.raises(ContextRefusal) as refusal:
        lean_audit.main(arguments)
    assert refusal.value.code == "LEAN_SOURCE_CHANGED"
    assert observed == [sources]
    assert lean_context.lean_path("axioms.txt").read_bytes() == original_report
    assert not lean_context.current_path("lean/axiom_audit_receipt.json").exists()
    assert not lean_context.current_path("lean/sources/manifest.json").exists()


def test_snapshot_rejects_an_inventory_newer_than_the_audit(lean_context: LevelEngineContext) -> None:
    sources = lean_build.source_hashes(lean_build.workspace())
    lean_context.lean_path("AxiomReport.lean").write_text("#print axioms Changed.unchecked\n", encoding="ascii")
    with pytest.raises(ContextRefusal) as refusal:
        lean_audit.snapshot_sources(b"Fixture.checked: (none)\n", sources)
    assert refusal.value.code == "LEAN_SOURCE_CHANGED"
    assert not lean_context.current_path("lean/sources/manifest.json").exists()


def test_successful_audit_publishes_the_audited_source_identity(
    lean_context: LevelEngineContext, monkeypatch: pytest.MonkeyPatch,
) -> None:
    sources = lean_build.source_hashes(lean_build.workspace())
    lean_build.write_receipt("lean/build_receipt.json", {
        "returncode": 0, "sources_stable": True, "toolchain": lean_build.PINNED_TOOLCHAIN,
        "sources": sources,
    })
    monkeypatch.setattr(lean_audit, "run_lean", lambda arguments, root: CompletedProcess(
        arguments, 0, "'Fixture.checked' does not depend on any axioms\n", ""))
    monkeypatch.setattr(lean_audit, "reported", lambda: ["Fixture.checked"])
    assert lean_audit.main([]) == 0
    receipt = json.loads(lean_context.current_path("lean/axiom_audit_receipt.json").read_text())
    assert receipt["sources"] == sources
    manifest = json.loads(lean_context.current_path("lean/sources/manifest.json").read_text())
    assert manifest["sources"]["research_programs/level_engine/AxiomReport.lean"]["sha256"] == sources[
        "research_programs/level_engine/AxiomReport.lean"]
