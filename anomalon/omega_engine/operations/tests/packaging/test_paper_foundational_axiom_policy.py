"""Exercise source-pinned real paper classifiers without Lean or deposit builds.

The Atlas owners moved to LGGR. Their exact committed verifier implementations
remain test inputs in the checksum-bound source capsule; no case is skipped.
The education verifier remains live in this repository.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import subprocess
import sys
import zipfile
from pathlib import Path
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[5]
PAPERS = Path("papers")
LGGR = PAPERS
OWNERS = {
    "role": PAPERS / "004_role_non_impersonation_and_authority_preservation/verify_deposit.py",
    "lggr_ii": LGGR / "lggr_ii_organizational_gluing/verify_deposit.py",
    "lggr_ii_builder": LGGR / "lggr_ii_organizational_gluing/scripts/build_paper_artifacts.py",
    "lggr_iii": LGGR / "lggr_iii_epk_gtla_overlay/verify_deposit.py",
    "lggr_iv": LGGR / "lggr_iv_finite_presentations_completion_relative/verify_deposit.py",
    "lggr_iv_builder": LGGR / "lggr_iv_finite_presentations_completion_relative/scripts/build_paper_artifacts.py",
    "education": Path(
        "anomalon/omega_engine/ppo/architecture_review/099_project_anomalon/"
        "001_fully_governed_and_auditable_agentic_ai_systems/verify.py"
    ),
}
VERSION = "Lean (version 4.35.0, fixture)"
TOOLCHAIN = "leanprover/lean4:v4.35.0"


@pytest.fixture(scope="session")
def policy_sources(tmp_path_factory):
    fixture = ROOT / "anomalon/omega_engine/operations/tests/fixtures/paper_axiom_policy"
    manifest = json.loads((fixture / "source_manifest.json").read_text(encoding="utf-8"))
    archive = fixture / "owner_sources.zip"
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == manifest["archive_sha256"]
    destination = tmp_path_factory.mktemp("paper-policy-sources")
    with zipfile.ZipFile(archive) as source:
        names = source.namelist()
        assert len(names) == len(set(names)) and set(names) == set(manifest["files"])
        for name in names:
            path = (destination / name).resolve()
            assert path.is_relative_to(destination.resolve()) and path.suffix == ".py"
            data = source.read(name)
            assert hashlib.sha256(data).hexdigest() == manifest["files"][name]["sha256"]
            git_blob = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
            assert hashlib.sha1(git_blob).hexdigest() == manifest["files"][name]["git_blob"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    return destination


@pytest.fixture(params=tuple(OWNERS), ids=tuple(OWNERS))
def policy_owner(request, monkeypatch, policy_sources):
    """Load each real module while prohibiting import-time execution and writes."""
    owner = request.param
    name = f"paper_axiom_policy_fixture_{owner}"
    source_root = ROOT if owner == "education" else policy_sources
    spec = importlib.util.spec_from_file_location(name, source_root / OWNERS[owner])
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    missing = object()
    previous = sys.modules.get(name, missing)
    sys.modules[name] = module

    def restore_module():
        if previous is missing:
            sys.modules.pop(name, None)
        else:
            sys.modules[name] = previous

    request.addfinalizer(restore_module)
    prior_path = list(sys.path)
    prior_dependency = sys.modules.pop("deposit_paths", None)

    def forbidden_import_effect(*_args, **_kwargs):
        raise AssertionError("paper verification imports must not run commands or write files")

    try:
        with monkeypatch.context() as guard:
            guard.setattr(subprocess, "run", forbidden_import_effect)
            guard.setattr(Path, "write_text", forbidden_import_effect)
            guard.setattr(Path, "write_bytes", forbidden_import_effect)
            spec.loader.exec_module(module)
    finally:
        sys.path[:] = prior_path
        sys.modules.pop("deposit_paths", None)
        if prior_dependency is not None:
            sys.modules["deposit_paths"] = prior_dependency
    return owner, module


def _reports(module, axiom: str) -> str:
    declarations = getattr(module, "EXPECTED_CENSUS_DECLARATIONS", None)
    if declarations is None:
        declarations = getattr(module, "EXPECTED_AXIOM_DECLARATIONS", None)
    if declarations is None:
        count = getattr(module, "EXPECTED_AXIOM_REPORTS", 11)
        declarations = tuple(f"LGGR3.fixture_{index}" for index in range(count))
    return "\n".join(
        f"'{declaration}' depends on axioms: [Quot.sound, {axiom}]"
        for declaration in declarations
    ) + "\n"


def _exercise_existing_gate(policy_owner, axiom: str, tmp_path, monkeypatch) -> list[str]:
    owner, module = policy_owner
    census = _reports(module, axiom)
    if owner.endswith("_builder"):
        try:
            module.validate_axiom_census(census)
        except SystemExit as error:
            return [str(error)]
        return []

    lean = tmp_path / "lean4"
    lean.mkdir()
    for name in ("lakefile.lean", "Core.lean", "Census.lean", "check_axioms.lean"):
        (lean / name).write_text("-- Fixture input; external elaboration is intercepted.\n", encoding="utf-8")
    (lean / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")

    if owner == "education":
        source = lean / "CompositionalAssurance"
        source.mkdir()
        (source / "Fixture.lean").write_text("theorem fixture : True := by trivial\n", encoding="utf-8")
        (lean / "AXIOM_REPORT_CompositionalAssurance.txt").write_text(
            f"CompositionalAssurance.fixture : [Quot.sound, {axiom}]\n",
            encoding="utf-8",
        )
        return [] if module.check_axiom_report(tmp_path) else ["axiom report check failed"]

    def recorded_process(command, *_args, **_kwargs):
        assert command[0] == "lake", f"unexpected external command: {command}"
        output = ""
        if "--version" in command:
            output = VERSION
        elif command[-1] in {"Census.lean", "check_axioms.lean"}:
            output = census
        return SimpleNamespace(returncode=0, stdout=output, stderr="")

    monkeypatch.setattr(module.subprocess, "run", recorded_process)
    monkeypatch.setattr(module, "ROOT", tmp_path)
    if owner == "role":
        return module.check_lean()
    if owner == "lggr_ii":
        (lean / "axiom_report.txt").write_text(
            module._render_axiom_report(VERSION, census), encoding="utf-8"
        )
        return module.run_lean(tmp_path)
    if owner == "lggr_iv":
        return module.check_lean_suite()
    assert owner == "lggr_iii"
    (lean / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
    for relative in module.HANDLE_FILES:
        target = tmp_path / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("", encoding="utf-8")
    (lean / "AXIOM_REPORT.txt").write_text(
        "Local Green, Global Red III — theorem-level Lean axiom report\n"
        "Date: 2026-10-15\n"
        f"Toolchain: {TOOLCHAIN}\n"
        "Default build target: LGGR3 (Core.lean)\n"
        "Census command: lake env lean check_axioms.lean\n"
        f"Theorem reports: {module.EXPECTED_AXIOM_REPORTS}\n\n"
        + census,
        encoding="utf-8",
    )
    problems, _output = module.run_lean()
    return problems


def test_live_paper_gate_accepts_classical_choice(policy_owner, tmp_path, monkeypatch):
    assert _exercise_existing_gate(policy_owner, "Classical.choice", tmp_path, monkeypatch) == []


@pytest.mark.parametrize("axiom", ("sorryAx", "Fixture.injectedAxiom"))
def test_live_paper_gate_refuses_nonstandard_axioms(policy_owner, axiom, tmp_path, monkeypatch, capsys):
    problems = _exercise_existing_gate(policy_owner, axiom, tmp_path, monkeypatch)
    output = capsys.readouterr().out
    assert problems
    assert axiom in output or any(axiom in problem for problem in problems)
