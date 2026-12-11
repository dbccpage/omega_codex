"""Mutation bridge runner on a throwaway repository. AuthorityEffect: None."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_cognitive_operations.domain.mutation_bridge import BridgeRefusal
from omega_engine_cognitive_operations.use_cases import run_mutation_bridge as run

MODULE = "def f(a):\n    return a > 3\n"
TESTS = '''
from pkgx.mod import f


def test_high():
    assert f(4) is True


def test_low():
    assert f(0) is False


def test_trivial():
    assert True
'''


def _repo(tmp_path: Path) -> Path:
    (tmp_path / "pkgx").mkdir()
    (tmp_path / "pkgx" / "__init__.py").write_text("")
    (tmp_path / "pkgx" / "mod.py").write_text(MODULE)
    (tmp_path / "tests").mkdir()
    (tmp_path / "tests" / "test_mod.py").write_text(TESTS)
    manifest = {
        "schema": run.SCHEMA_MANIFEST,
        "operator_set": {"id": "x", "operators": []},
        "mutant_cap_per_file": 12,
        "test_price": 1,
        "files": [
            {
                "path": "pkgx/mod.py", "module": "pkgx.mod", "lines": 2,
                "sha256": run.sha256_file(tmp_path / "pkgx" / "mod.py"),
                "test_path": "tests/test_mod.py",
                "test_sha256": run.sha256_file(tmp_path / "tests" / "test_mod.py"),
            }
        ],
    }
    (tmp_path / "manifest.json").write_text(json.dumps(manifest))
    return tmp_path


def test_run_writes_a_deterministic_report(tmp_path: Path) -> None:
    repo = _repo(tmp_path)
    args = ["--repo", str(repo), "--manifest", "manifest.json", "--workers", "2"]
    assert run.main([*args, "--run", "--report", "r1.json"]) == 0
    assert run.main([*args, "--run", "--report", "r2.json"]) == 0
    first = (repo / "r1.json").read_bytes()
    assert first == (repo / "r2.json").read_bytes()
    rec = json.loads(first)["files"][0]
    assert rec["status"] == "VERIFIED_FINITE" and rec["unparse_control_all_pass"] is True
    assert [m["operator"] for m in rec["mutants"]] == ["RETURN_NONE", "CMP_FLIP", "CONST_OFF_BY_ONE"]
    assert rec["killed"] == ["M1", "M2", "M3"]
    assert rec["surviving"] == []
    assert len(rec["tests"]) == 3
    assert rec["test_ease"]["min_cover_cost"] == 1
    # the trivial test is constant on the carrier, so removing it leaves classCount unchanged,
    # and the syntactic probe flags it: the two readings agree on this suite
    assert rec["probe_agreement"]["agree"] is True
    assert rec["probe_agreement"]["removal_neutral"] == 1


def test_run_refuses_a_changed_frozen_file(tmp_path: Path) -> None:
    repo = _repo(tmp_path)
    (repo / "pkgx" / "mod.py").write_text(MODULE + "\n# edit\n")
    assert run.main(["--repo", str(repo), "--manifest", "manifest.json", "--run"]) == 2
    with pytest.raises(BridgeRefusal) as err:
        run.verify_manifest(repo, json.loads((repo / "manifest.json").read_text()))
    assert err.value.code == "DIGEST_MISMATCH"


def test_run_refuses_cap_out_of_bounds(tmp_path: Path) -> None:
    repo = _repo(tmp_path)
    assert run.main(["--repo", str(repo), "--manifest", "manifest.json", "--run", "--cap", "99"]) == 2


def test_committed_manifest_names_twenty_files_with_digests() -> None:
    manifest = json.loads((run.REPO_ROOT / run.MANIFEST_PATH).read_text(encoding="utf-8"))
    assert manifest["schema"] == run.SCHEMA_MANIFEST
    assert len(manifest["files"]) == 20
    assert [f["path"] for f in manifest["files"]] == sorted(f["path"] for f in manifest["files"])
    assert all(len(f["sha256"]) == 64 and len(f["test_sha256"]) == 64 for f in manifest["files"])
