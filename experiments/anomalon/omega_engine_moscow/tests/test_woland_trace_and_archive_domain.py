"""Trace and archive domain checks. AuthorityEffect: None.

DDA/UGT/UNS dual projection and the textbook section 14 purity control have
no Python function in omega_engine, os, or operations. Those tests import the
closest real module and fail there. Archive custody calls the existing
restore and SHA-256 functions on a temp tree only.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from pathlib import Path

import pytest

MOSCOW = Path(__file__).resolve().parents[1]
RUN_REPORTING_RS = (
    MOSCOW
    / "omega_engine"
    / "anomalon_main"
    / "crates_rs"
    / "omega_woland"
    / "src"
    / "run_reporting.rs"
)
RUN_PERSISTENCE_RS = RUN_REPORTING_RS.with_name("run_persistence.rs")
OS_TASK_PY = MOSCOW / "os" / "anomalon_main" / "domain" / "task.py"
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


def _project_record(reporting, record: dict):
    """Call DDA, UGT, and UNS projections of one record. No local copy."""
    return {
        "dda": reporting.project_dda(record),
        "ugt": reporting.project_ugt(record),
        "uns": reporting.project_uns(record),
    }


def test_t_w017_001_dual_projection_from_one_record():
    """AuthorityEffect: None."""
    reporting_py = RUN_REPORTING_RS.with_suffix(".py")
    if not reporting_py.is_file():
        raise ImportError(
            "no Python DDA/UGT/UNS projection from one record; "
            f"closest is {RUN_REPORTING_RS}::project_run_reports "
            f"(UNS novella_md and UTS uts_jsonl) and "
            f"{RUN_PERSISTENCE_RS}::dda_tape"
        )
    reporting = _load_py(reporting_py, "woland_run_reporting_w017")
    record_a = {"record_id": "a", "statement": "2+2=4"}
    record_b = {"record_id": "b", "statement": "2+2=5"}
    projected_a = _project_record(reporting, record_a)
    projected_b = _project_record(reporting, record_b)
    assert set(projected_a) == {"dda", "ugt", "uns"}
    assert projected_a != projected_b
    again = _project_record(reporting, record_a)
    assert again == projected_a
    for view in projected_a.values():
        if isinstance(view, dict) and "authority_effect" in view:
            assert str(view["authority_effect"]).lower() == "none"


def test_t_w018_001_os_purity_is_not_correctness():
    """AuthorityEffect: None."""
    os_textbooks = [
        path
        for path in (MOSCOW / "os").rglob("textbook.md")
        if path.is_file()
    ]
    if not os_textbooks:
        raise ImportError(
            "os tree has no textbook.md section 14 evaluator; "
            f"closest is {TEXTBOOK_MD} Part XIV "
            "(collegial healing: text purity is not correctness)"
        )
    task = _load_py(OS_TASK_PY, "oeos_task_w018")
    evaluate = task.evaluate_textbook_section_14_negative_control
    pure_wrong = evaluate(
        pure=True,
        statement="1=0",
        correct=False,
        source=os_textbooks[0],
    )
    assert pure_wrong is False or getattr(pure_wrong, "ok", False) is False
    purity_as_correctness = evaluate(
        pure=True,
        statement="1=0",
        correct=False,
        source=os_textbooks[0],
        purity_counts_as_correctness=True,
    )
    assert purity_as_correctness is False or getattr(purity_as_correctness, "accepted", True) is False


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
    """AuthorityEffect: None. Temp tree only; does not touch the real archive."""
    kept = TEXTBOOK_MD
    assert kept.is_file()
    before = kept.read_bytes()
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
    assert kept.read_bytes() == before
