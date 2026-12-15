"""Focused tests for omega.run_corpus_receipt.v1 (not executed in this session)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_runtimes.run_corpus_receipt import (
    AUTHORITY_EFFECT,
    SCHEMA_VERSION,
    RunCorpusError,
    compact_runs,
    prune_sources_after_verify,
    verify_run_corpus,
)


def _write_run(root: Path, run_id: str, mode: str, *, solved: bool = True) -> None:
    d = root / run_id
    d.mkdir(parents=True)
    manifest = {
        "run_id": run_id,
        "mode": mode,
        "solved": solved,
        "terminal_status": "CandidatesGenerated" if solved else "Refused",
        "authority": {"is_auth": False, "reason": "NoAuthorityTerminal"},
        "steps": [{"n": 1}] if solved else [],
    }
    (d / "manifest.json").write_text(
        json.dumps(manifest, sort_keys=True), encoding="utf-8"
    )
    (d / "artifact.txt").write_text(f"body-{run_id}\n", encoding="utf-8")


def test_deterministic_corpus_output(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    _write_run(runs, "r-proofer-1", "proofer")
    _write_run(runs, "r-ideas-1", "candidate_ideas")
    _write_run(runs, "r-op-1", "operator")
    out_a = tmp_path / "pkg_a"
    out_b = tmp_path / "pkg_b"
    a = compact_runs(source_roots=[runs], output_dir=out_a, include_archive=True)
    b = compact_runs(source_roots=[runs], output_dir=out_b, include_archive=True)
    assert a.root_hash == b.root_hash
    assert a.archive_sha256 == b.archive_sha256
    assert a.manifest["schema"] == SCHEMA_VERSION
    assert a.manifest["authority_effect"] == AUTHORITY_EFFECT
    den = a.aggregate["denominators"]
    assert den["standard_manifest_count"] == 3
    assert den["file_count"] == 6  # 3 manifests + 3 artifacts
    verify_run_corpus(out_a)


def test_file_archive_root_hash_tamper(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    _write_run(runs, "r1", "proofer")
    out = tmp_path / "pkg"
    compact_runs(source_roots=[runs], output_dir=out, include_archive=True)
    # Root hash tamper
    man_path = out / "corpus_manifest.json"
    man = json.loads(man_path.read_text(encoding="utf-8"))
    man["root_hash"] = "0" * 64
    man_path.write_text(json.dumps(man, sort_keys=True), encoding="utf-8")
    with pytest.raises(RunCorpusError, match="root_hash"):
        verify_run_corpus(out)

    # Restore via re-compact for archive tamper path
    out2 = tmp_path / "pkg2"
    compact_runs(source_roots=[runs], output_dir=out2, include_archive=True)
    arch = out2 / "sources.zip"
    raw = bytearray(arch.read_bytes())
    raw[-1] ^= 0x01
    arch.write_bytes(bytes(raw))
    with pytest.raises(RunCorpusError, match="archive"):
        verify_run_corpus(out2)


def test_malformed_and_incomplete_accounting(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    _write_run(runs, "ok", "proofer")
    bad = runs / "bad"
    bad.mkdir()
    (bad / "manifest.json").write_text("{not-json", encoding="utf-8")
    incomplete = runs / "incomplete"
    incomplete.mkdir()
    (incomplete / "only.txt").write_text("x", encoding="utf-8")
    out = tmp_path / "pkg"
    result = compact_runs(source_roots=[runs], output_dir=out, include_archive=True)
    assert result.manifest["malformed_run_count"] == 1
    assert result.manifest["incomplete_run_count"] == 1
    assert result.aggregate["denominators"]["malformed_run_count"] == 1
    assert result.aggregate["denominators"]["incomplete_run_count"] == 1


def test_no_deletion_by_default(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    _write_run(runs, "r1", "operator")
    marker = runs / "r1" / "artifact.txt"
    before = marker.read_bytes()
    out = tmp_path / "pkg"
    compact_runs(source_roots=[runs], output_dir=out, include_archive=True)
    assert marker.read_bytes() == before


def test_pruning_refuses_without_dual_flags(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    _write_run(runs, "r1", "proofer")
    out = tmp_path / "pkg"
    compact_runs(source_roots=[runs], output_dir=out, include_archive=True)
    with pytest.raises(RunCorpusError, match="prune requires both"):
        prune_sources_after_verify(
            package_dir=out,
            source_roots=[runs],
            confirm_prune=False,
            prune_source=True,
        )


def test_pruning_refuses_when_excluded_inputs(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    _write_run(runs, "r1", "proofer")
    out = tmp_path / "pkg"
    compact_runs(source_roots=[runs], output_dir=out, include_archive=True)
    # Inject exclusion into manifest to simulate untracked exclusion
    man_path = out / "corpus_manifest.json"
    man = json.loads(man_path.read_text(encoding="utf-8"))
    man["excluded"] = [{"path": "ghost", "reason": "source_root_missing"}]
    # recompute root_hash would fail verify first — prune checks excluded before/after verify
    # Place exclusion and fix root_hash by re-digest is complex; call prune path that
    # checks excluded after verify — so first make verify pass by not changing root body
    # fields used in root hash. excluded IS part of root hash body, so recompute:
    from omega_runtimes.run_corpus_receipt import digest_payload

    body = {
        "aggregate": man["aggregate"],
        "archive_sha256": man["archive_sha256"],
        "base_git_commit": man["base_git_commit"],
        "files": man["files"],
        "generator_version": man["generator_version"],
        "query_definitions": man["query_definitions"],
        "schema": man["schema"],
        "source_roots": man["source_roots"],
        "excluded": man["excluded"],
        "malformed_run_count": man["malformed_run_count"],
        "incomplete_run_count": man["incomplete_run_count"],
        "exclude_globs": man["exclude_globs"],
    }
    man["root_hash"] = digest_payload(body)
    man_path.write_text(json.dumps(man, sort_keys=True, separators=(",", ":")) + "\n")
    with pytest.raises(RunCorpusError, match="excluded"):
        prune_sources_after_verify(
            package_dir=out,
            source_roots=[runs],
            confirm_prune=True,
            prune_source=True,
        )


def test_no_solved_to_proof_semantic_lift(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    _write_run(runs, "r1", "proofer", solved=True)
    out = tmp_path / "pkg"
    result = compact_runs(source_roots=[runs], output_dir=out, include_archive=False)
    rates = result.aggregate["rates"]
    assert "pipeline_completion_rate" in rates
    blob = json.dumps(result.aggregate)
    assert "theorem" not in blob.casefold() or "not a proof" in blob.casefold()
    assert all(
        "proof" not in n.casefold() or "not" in n.casefold()
        for n in result.aggregate["semantic_nonclaims"]
    )
    # rates note must forbid proof reading
    assert "NOT a proof" in rates["pipeline_completion_rate"]["note"]
