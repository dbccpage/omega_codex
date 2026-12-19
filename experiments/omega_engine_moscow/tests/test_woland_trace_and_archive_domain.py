"""Trace and archive domain checks. AuthorityEffect: None.

W-017 and W-018 call omega_woland::run_reporting::project_run_reports through
the existing harness binary. There is no project_ugt. The live triple is the
observation rendered into the narrative, the UTS jsonl, and the UNS novella.
Archive custody calls the existing restore and SHA-256 functions on a temp tree only.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

MOSCOW = Path(__file__).resolve().parents[1]
ROOT = Path(__file__).resolve().parents[4]
RUN_REPORTING_RS = ROOT / "src" / "omega_engine" / "woland" / "run_reporting.rs"
RUN_PERSISTENCE_RS = RUN_REPORTING_RS.with_name("run_persistence.rs")
OS_TASK_PY = ROOT / "omega_engine_operating_system" / "domain" / "task.py"
TEXTBOOK_MD = (
    MOSCOW / "_archive" / "wave0_v13" / "omega_engine" / "moscow" / "textbook.md"
)
DISTILL_PY = MOSCOW / "analyze_routine" / "matryoshka_distill.py"


def _load_py(path: Path, name: str):
    if not path.is_file():
        raise ImportError(path)
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


_PROJECT_BINARY: Path | None = None
DENSITY_SENTENCE = "Density diagnostics do not establish task correctness."
SBE_SENTENCE = "The SBE measures text structure, not correctness."


def _project_binary() -> Path:
    """Ask Cargo once. The binary is the existing project_run_reports function."""
    global _PROJECT_BINARY
    if _PROJECT_BINARY is not None:
        return _PROJECT_BINARY
    suffix = ".exe" if os.name == "nt" else ""
    target = Path(tempfile.gettempdir()) / "woland-target-w015"
    exe = target / "debug" / f"w017_project{suffix}"
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(target)
    subprocess.run(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--manifest-path",
            str(MOSCOW / "tests" / "w015_intergate_harness" / "Cargo.toml"),
            "-p",
            "w015_gate_eval",
            "--bin",
            "w017_project",
        ],
        check=True,
        env=env,
    )
    _PROJECT_BINARY = exe
    return exe


def _project(history: dict, context: dict, source_reference: str = "w017#record") -> dict:
    completed = subprocess.run(
        [str(_project_binary())],
        input=json.dumps(
            {
                "history": history,
                "context": context,
                "source_reference": source_reference,
            }
        ),
        text=True,
        capture_output=True,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
    projected = json.loads(completed.stdout)
    assert projected["authority_effect"] == "None"
    assert projected["schema_version"] == "omega.woland.run-reports.v1"
    return projected


def _history(statement: str, receipt_id: str = "receipt-same") -> dict:
    return {
        "run_id": "w017",
        "receipt_id": receipt_id,
        "density": {"purity": "99/100", "statement": statement},
        "observations": [
            {"statement": statement, "role_id": "witness", "status": "recorded"}
        ],
    }


def test_t_w017_001_dual_projection_from_one_record():
    """One project_run_reports call. Differing statements diverge. receipt_id does not."""
    assert RUN_REPORTING_RS.is_file()
    assert not RUN_REPORTING_RS.with_suffix(".py").is_file()
    assert "pub fn project_run_reports(" in RUN_REPORTING_RS.read_text(encoding="utf-8")
    assert "pub fn dda_tape(" in RUN_PERSISTENCE_RS.read_text(encoding="utf-8")
    context = {"work_status": "CHECKED", "evidence_verdict": "Fail"}
    left = _project(_history("2+2=4"), context)
    right = _project(_history("2+2=5"), context)
    again = _project(_history("2+2=4"), context)
    assert again == left
    assert left["source_sha256"] != right["source_sha256"]
    assert left["novella_md"] != right["novella_md"]
    assert left["uts_jsonl"] != right["uts_jsonl"]
    assert "2+2=4" in left["novella_md"]
    assert "2+2=5" in right["novella_md"]
    assert "2+2=5" not in left["novella_md"]
    same_statement = _project(_history("2+2=4", receipt_id="receipt-other"), context)
    assert same_statement["source_sha256"] == left["source_sha256"]
    assert same_statement["novella_md"] == left["novella_md"]
    assert same_statement["uts_jsonl"] == left["uts_jsonl"]


def test_t_w018_001_os_purity_is_not_correctness():
    """The echoed verdict is the supplied label. Purity does not choose it."""
    # The textbook was retired; the historical receipt preserves the quotation,
    # not a fresh verification of the missing source.
    assert not TEXTBOOK_MD.exists()
    historical = MOSCOW / "analyze_routine" / "WOLAND_RETINUE_DONE.md"
    assert SBE_SENTENCE in historical.read_text(encoding="utf-8")
    assert "def evaluate_textbook_section_14_negative_control" not in OS_TASK_PY.read_text(
        encoding="utf-8"
    )
    context_fail = {"work_status": "CHECKED", "evidence_verdict": "Fail"}
    history = _history("1=0")
    failed = _project(history, context_fail, "w018#record")
    assert DENSITY_SENTENCE in failed["novella_md"]
    assert "1=0" in failed["novella_md"]
    assert "99/100" in failed["novella_md"]
    assert '"evidence_verdict": "Fail"' in failed["novella_md"]
    assert '"evidence_verdict": "Pass"' not in failed["novella_md"]
    assert failed["authority_effect"] == "None"
    low = _history("1=0")
    low["density"]["purity"] = "1/100"
    low_failed = _project(low, context_fail, "w018#record")
    assert '"evidence_verdict": "Fail"' in low_failed["novella_md"]
    assert '"evidence_verdict": "Pass"' not in low_failed["novella_md"]
    assert "1=0" in low_failed["novella_md"]
    assert "1/100" in low_failed["novella_md"]
    assert low_failed["source_sha256"] != failed["source_sha256"]
    echoed = _project(
        history,
        {"work_status": "CHECKED", "evidence_verdict": "Pass"},
        "w018#record",
    )
    assert '"evidence_verdict": "Pass"' in echoed["novella_md"]
    assert '"evidence_verdict": "Fail"' not in echoed["novella_md"]
    assert "1=0" in echoed["novella_md"]
    assert "99/100" in echoed["novella_md"]
    assert DENSITY_SENTENCE in echoed["novella_md"]
    assert echoed["source_sha256"] == failed["source_sha256"]
    assert echoed["authority_effect"] == "None"


def _write_manifest(run_dir: Path, item: dict) -> None:
    manifest = {
        "authority_effect": "None",
        "archive_root": str(Path(item["archive_path"]).parent).replace("\\", "/"),
        "items": [item],
    }
    path = run_dir / "distillation" / "archive_manifest.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(manifest) + "\n", encoding="utf-8")


def _restore(distill, repo: Path, run_dir: Path) -> None:
    if not run_dir.resolve().is_relative_to(repo.resolve()):
        raise AssertionError("restore refused outside the temp tree")
    distill.cmd_restore(
        argparse.Namespace(out_dir=str(run_dir), apply=True),
        repo,
        repo / "experiments" / "anomalon" / "omega_engine_moscow",
    )


def test_t_w025_001_operations_archive_custody_recomputes_bytes(tmp_path: Path):
    """AuthorityEffect: None. Temp tree only; does not touch the live operations owner."""
    # The source was retired. Exercise restore custody only in the temp tree.
    assert not TEXTBOOK_MD.exists()
    assert not (MOSCOW / "_archive").exists()
    live_result = ROOT / "omega_engine_operations" / "domain" / "rop" / "result.py"
    before_live = live_result.read_bytes()
    distill = _load_py(DISTILL_PY, "matryoshka_distill_w025")

    payload = b"w025-custody-bytes\n"
    digest = distill.sha256_bytes(payload)
    repo = tmp_path / "repo"
    archive_rel = "experiments/anomalon/omega_engine_moscow/_archive/w025_fixture/payload.bin"
    original_rel = "experiments/anomalon/omega_engine_moscow/operations/w025_fixture/payload.bin"
    archive = repo / archive_rel
    archive.parent.mkdir(parents=True)
    archive.write_bytes(payload)
    run_dir = repo / "runs" / "w025"
    good = {
        "original_path": original_rel,
        "archive_path": archive_rel,
        "sha256": digest,
        "bytes": len(payload),
        "status": "CORRUPT",
    }
    _write_manifest(run_dir, good)
    _restore(distill, repo, run_dir)
    restored = (repo / original_rel).read_bytes()
    assert distill.sha256_bytes(restored) == good["sha256"]
    assert restored == payload
    assert good["status"] != "OK"
    written = json.loads((run_dir / "distillation" / "archive_manifest.json").read_text(encoding="utf-8"))
    assert written["authority_effect"] == "None"
    assert written["items"][0]["status"] == "CORRUPT"

    bad_repo = tmp_path / "bad-repo"
    bad_archive = bad_repo / archive_rel
    bad_archive.parent.mkdir(parents=True)
    bad_archive.write_bytes(payload)
    bad_run = bad_repo / "runs" / "w025"
    bad = {
        "original_path": original_rel,
        "archive_path": archive_rel,
        "sha256": distill.sha256_bytes(b"different-bytes\n"),
        "bytes": len(payload),
        "status": "OK",
    }
    _write_manifest(bad_run, bad)
    assert distill.sha256_bytes(bad_archive.read_bytes()) != bad["sha256"]
    with pytest.raises(RuntimeError, match="SHA-256 mismatch"):
        _restore(distill, bad_repo, bad_run)
    assert bad_archive.is_file()
    assert not (bad_repo / original_rel).exists()
    assert not TEXTBOOK_MD.exists()
    assert live_result.read_bytes() == before_live
    assert not (MOSCOW / "operations").exists()
