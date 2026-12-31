"""W-RUN unit, e2e, mutation, and integration checks of matryoshka_distill."""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import sys
import urllib.request
from pathlib import Path

import pytest

TEST_FILE = Path(__file__).resolve()
TEST_DIR = TEST_FILE.parent
MOSCOW_ROOT = TEST_DIR.parent
MODULE_PATH = MOSCOW_ROOT / "analyze_routine" / "matryoshka_distill.py"
REPO_ROOT = TEST_DIR.parents[3]

_spec = importlib.util.spec_from_file_location("matryoshka_distill_w_run_kinds", MODULE_PATH)
m = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = m
_spec.loader.exec_module(m)


def _refuse_http(*_args, **_kwargs):
    raise AssertionError("HTTP call occurred")


@pytest.fixture(autouse=True)
def _block_network(monkeypatch):
    monkeypatch.setattr(urllib.request, "urlopen", _refuse_http)
    monkeypatch.setattr(m.urllib.request, "urlopen", _refuse_http)
    yield


def _resolve_wave0_source(rel: str) -> Path:
    direct = REPO_ROOT / rel
    if direct.is_file():
        return direct
    prefix = "experiments/anomalon/omega_engine_moscow/"
    if rel.startswith(prefix):
        archived = MOSCOW_ROOT / "_archive" / "wave0_v13" / rel[len(prefix):]
        if archived.is_file():
            return archived
    raise FileNotFoundError(rel)


def _write_wave0_fixture(repo: Path) -> Path:
    moscow = repo / "experiments" / "anomalon" / "omega_engine_moscow"
    moscow.mkdir(parents=True, exist_ok=True)
    rows = ["name\tlocation\ttype\tstructure\trelation\tbecause"]
    for rel in sorted(m.WAVE0_PATHS):
        dst = repo / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(_resolve_wave0_source(rel).read_bytes())
        rows.append(f"{Path(rel).name}\tomega_engine/moscow\tOMEGA_ENGINE\tomega_engine\tdefines\tfixture")
    held = moscow / "woland"
    held.mkdir(parents=True, exist_ok=True)
    (held / "002_first_consolidation.md").write_text("held out\n", encoding="utf-8")
    (held / "003_kwik_kwio_and_matryoshka_design.md").write_text("held out\n", encoding="utf-8")
    (held / "not_presented.md").write_text("never presented\n", encoding="utf-8")
    rows.append("002_first_consolidation.md\twoland\tOMEGA_ENGINE\twoland\tdefines\tfixture")
    rows.append("003_kwik_kwio_and_matryoshka_design.md\twoland\tOMEGA_ENGINE\twoland\tdefines\tfixture")
    (moscow / "_omega_engine_files_sorted.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    return moscow


def _patch_git(monkeypatch):
    monkeypatch.setattr(m, "get_git_head_and_dirty", lambda _root: ("b" * 40, set()))
    monkeypatch.setattr(m, "get_tracked_paths", lambda _root: set(m.WAVE0_PATHS))


def _plan_args(out_dir: Path) -> argparse.Namespace:
    return argparse.Namespace(
        wave="0",
        structures="",
        relations="defines",
        extensions=".md",
        extra_roots="",
        no_snapshot_dirty=True,
        max_batch_tokens=24000,
        max_file_bytes=65536,
        out_dir=str(out_dir),
    )


def test_w_run_unit_pick_different_family():
    pool = list(m.DEFAULT_FREE_MODELS)
    avoid = pool[0]
    chosen = m.pick_different_family(avoid, pool)
    different = [item for item in pool if m.model_family(item) != m.model_family(avoid)]
    assert chosen in different
    same = [item for item in pool if m.model_family(item) == m.model_family(avoid)]
    with pytest.raises(RuntimeError) as exc:
        m.pick_different_family(avoid, same)
    assert "M-08" in str(exc.value)


def test_w_run_e2e_main_plan_on_fixture(tmp_path, monkeypatch):
    repo = tmp_path / "fixture_repo"
    _write_wave0_fixture(repo)
    _patch_git(monkeypatch)
    monkeypatch.setattr(m, "find_repo_root", lambda _start: repo)
    out_dir = tmp_path / "plan_out"
    monkeypatch.setattr(
        sys,
        "argv",
        ["matryoshka_distill.py", "plan", "--wave", "0", "--out-dir", str(out_dir), "--no-snapshot-dirty"],
    )
    assert m.main() == 0
    manifest_path = out_dir / "distillation" / "source_manifest.json"
    rows = json.loads(manifest_path.read_text(encoding="utf-8"))
    paths = {row["path"] for row in rows}
    assert paths == set(m.WAVE0_PATHS)
    for row in rows:
        raw = (repo / row["path"]).read_bytes()
        assert row["sha256"] == hashlib.sha256(raw).hexdigest()
        assert row["bytes"] == len(raw)
    batch_manifest = json.loads((out_dir / "batch_manifest.json").read_text(encoding="utf-8"))
    assert batch_manifest
    listed = (out_dir / "batches.tsv").read_text(encoding="utf-8")
    assert listed.splitlines()[0].startswith("batch_id\t")
    held_rels = (
        "experiments/anomalon/omega_engine_moscow/woland/002_first_consolidation.md",
        "experiments/anomalon/omega_engine_moscow/woland/003_kwik_kwio_and_matryoshka_design.md",
    )
    exclusions = json.loads((out_dir / "distillation" / "exclusions.json").read_text(encoding="utf-8"))
    excluded = {row["path"]: row.get("reason") for row in exclusions}
    for rel in held_rels:
        assert rel.endswith(".md") and rel.strip()
        assert m.wave0_feeds_extraction(rel) is False
        assert rel not in paths
        assert excluded.get(rel) == "wave0_admission"
    not_presented = "experiments/anomalon/omega_engine_moscow/woland/not_presented.md"
    assert (repo / not_presented).is_file()
    assert not_presented not in paths
    assert not_presented not in excluded
    held_002 = repo / "experiments" / "anomalon" / "omega_engine_moscow" / "woland" / "002_first_consolidation.md"
    assert held_002.read_text(encoding="utf-8") == "held out\n"


def _archive_tree(tmp_path: Path, completeness: str, stop_after: str):
    repo = tmp_path / "repo"
    moscow = repo / "experiments" / "anomalon" / "omega_engine_moscow"
    src = moscow / "woland" / "near_miss.md"
    src.parent.mkdir(parents=True, exist_ok=True)
    raw = b"near-miss fixture\n"
    src.write_bytes(raw)
    run_dir = moscow / "analyze_routine" / "runs" / "near_miss_run"
    dist = run_dir / "distillation"
    dist.mkdir(parents=True, exist_ok=True)
    (dist / "freeze.json").write_text("{}\n", encoding="utf-8")
    (dist / "core_invariants.json").write_text(
        json.dumps({"meta": {"run_completeness": completeness, "stop_after": stop_after}}) + "\n",
        encoding="utf-8",
    )
    digest = hashlib.sha256(raw).hexdigest()
    (dist / "source_manifest.json").write_text(
        json.dumps(
            [
                {
                    "path": "experiments/anomalon/omega_engine_moscow/woland/near_miss.md",
                    "sha256": digest,
                    "bytes": len(raw),
                    "origin_is_extra_root": False,
                }
            ]
        )
        + "\n",
        encoding="utf-8",
    )
    return repo, moscow, src, run_dir, dist


def test_w_run_mutation_archive_completeness_near_miss(tmp_path):
    repo, moscow, src, run_dir, dist = _archive_tree(tmp_path, "FULL", "l4")
    before = src.read_bytes()
    with pytest.raises(RuntimeError) as exc_exact:
        m.cmd_archive(argparse.Namespace(out_dir=str(run_dir), apply=True), repo, moscow)
    assert "Complete is not Authorized" in str(exc_exact.value)
    assert src.read_bytes() == before
    assert src.is_file()
    assert not (dist / "archive_manifest.json").exists()
    assert m.w_run_archive_authorized(str(src)) is False

    near_full = "FULL" + " "
    repo_b, moscow_b, src_b, run_b, dist_b = _archive_tree(tmp_path / "full_space", near_full, "l4")
    with pytest.raises(RuntimeError) as exc_full:
        m.cmd_archive(argparse.Namespace(out_dir=str(run_b), apply=False), repo_b, moscow_b)
    assert repr(near_full) in str(exc_full.value)
    assert "Complete is not Authorized" not in str(exc_full.value)
    assert src_b.is_file()
    assert src_b.read_bytes() == before
    assert not (dist_b / "archive_manifest.json").exists()

    near_stop = "l4" + " "
    repo_c, moscow_c, src_c, run_c, dist_c = _archive_tree(tmp_path / "l4_space", "FULL", near_stop)
    with pytest.raises(RuntimeError) as exc_stop:
        m.cmd_archive(argparse.Namespace(out_dir=str(run_c), apply=True), repo_c, moscow_c)
    assert repr(near_stop) in str(exc_stop.value)
    assert "Complete is not Authorized" not in str(exc_stop.value)
    assert src_c.read_bytes() == b"near-miss fixture\n"
    assert not (dist_c / "archive_manifest.json").exists()


def test_w_run_integration_plan_then_custody(tmp_path, monkeypatch):
    repo = tmp_path / "fixture_repo"
    moscow = _write_wave0_fixture(repo)
    _patch_git(monkeypatch)
    out_dir = tmp_path / "plan_out"
    m.cmd_plan(_plan_args(out_dir), repo, moscow)
    manifest_path = out_dir / "distillation" / "source_manifest.json"
    rows = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert m.verify_manifest_custody(repo, out_dir, rows) == []

    target_row = rows[0]
    target = repo / target_row["path"]
    original = target.read_bytes()
    target.write_bytes(original + b"\n")
    defects = m.verify_manifest_custody(repo, out_dir, rows)
    assert any(target_row["path"] in defect for defect in defects)

    target.write_bytes(original)
    assert m.verify_manifest_custody(repo, out_dir, json.loads(manifest_path.read_text(encoding="utf-8"))) == []
