"""Recorded source inventories do not admit replay wrappers or edited captures."""

import hashlib
import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

SOURCE = b"from ..reference_solver import solve\n"
SOURCE_PREFIX = "omega_engine_projects/mssn_sn_symgam/challenges/k_genesis_19l57g1/"


def oid(raw):
    return hashlib.sha1(
        b"blob " + str(len(raw)).encode() + b"\0" + raw, usedforsecurity=False
    ).hexdigest()


@pytest.fixture(params=["captured_sources", "history_recovered_sources"])
def estate(tmp_path, monkeypatch, request):
    layout = request.param
    subtree = "source_files" if layout == "captured_sources" else "recovered_sources"
    source = tmp_path / "bundle" / subtree / "judge_packet/checker.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(SOURCE)
    record = {"sha256": hashlib.sha256(SOURCE).hexdigest()}
    if layout == "captured_sources":
        record.update(path="judge_packet/checker.py", size=len(SOURCE), git_blob_oid=oid(SOURCE))
        manifest = {
            "source_commit": "1" * 40,
            "source_rechecked_before_execution": False,
            "files": [record],
        }
    else:
        record.update(
            byte_count=len(SOURCE),
            git_blob=oid(SOURCE),
            source_commit="1" * 40,
            source_relative_path=SOURCE_PREFIX + "judge_packet/checker.py",
            recovered_relative_path="docs/history_recovery/recovered_sources/judge_packet/checker.py",
            custody="RECOVERED_HISTORICAL_GIT_BLOB_SEPARATE_FROM_CURRENT_SNAPSHOT",
        )
        manifest = {
            "schema": "paper011.historical_recovery.v1",
            "source_commit": "1" * 40,
            "source_tree": "2" * 40,
            "file_count": 1,
            "total_bytes": len(SOURCE),
            "entries": [record],
        }
    path = tmp_path / "bundle/manifest.json"
    path.write_text(json.dumps(manifest))
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    monkeypatch.setattr(lints, "HISTORICAL_REPLAY_CONFIGS", {})
    item = (tmp_path, source, path, baseline, subtree, layout)
    repin(item, monkeypatch)
    return item


def repin(estate, monkeypatch):
    root, _, path, _, subtree, layout = estate
    monkeypatch.setattr(
        lints,
        "HISTORICAL_MANIFEST_TREES",
        (
            (
                path.relative_to(root).as_posix(),
                hashlib.sha256(path.read_bytes()).hexdigest(),
                subtree,
                layout,
            ),
        ),
    )


def run(estate):
    root, _, _, baseline, *_ = estate
    return lints.main(
        [
            "--repo-root",
            str(root),
            "--lint",
            "import_boundary",
            "--baseline",
            str(baseline),
            "--report",
        ]
    )


def rows(manifest, layout):
    return manifest["files" if layout == "captured_sources" else "entries"]


def test_only_exact_recorded_source_subtree_is_historical(estate, capsys):
    root, source, *_ = estate
    assert lints.historical_source_paths(root) == frozenset({source.relative_to(root).as_posix()})
    assert len(lints.run_lints(root, ("import_boundary",))["import_boundary"]) == 1
    assert run(estate) == 0
    assert "historical_source_bytes_verified=1" in capsys.readouterr().out
    wrapper = source.parents[2] / "judge_packet/replay.py"
    wrapper.parent.mkdir()
    wrapper.write_bytes(SOURCE)
    assert run(estate) == 1
    assert "NEW bundle/judge_packet/replay.py" in capsys.readouterr().out


@pytest.mark.parametrize("mutation", ["source", "missing", "extra", "manifest", "coherent"])
def test_source_and_manifest_tampering_refuse(estate, mutation, capsys):
    _, source, path, _, _, layout = estate
    assert run(estate) == 0
    if mutation == "missing":
        source.unlink()
    elif mutation == "extra":
        source.with_name("unregistered.py").write_bytes(SOURCE)
    elif mutation == "manifest":
        path.write_bytes(path.read_bytes() + b" ")
    else:
        changed = SOURCE + b"# changed\n"
        source.write_bytes(changed)
        if mutation == "coherent":
            value = json.loads(path.read_bytes())
            record = rows(value, layout)[0]
            record["sha256"] = hashlib.sha256(changed).hexdigest()
            record["size" if layout == "captured_sources" else "byte_count"] = len(changed)
            record["git_blob_oid" if layout == "captured_sources" else "git_blob"] = oid(changed)
            if layout == "history_recovered_sources":
                value["total_bytes"] = len(changed)
            path.write_text(json.dumps(value))
    assert run(estate) == 2
    assert "HISTORICAL_CUSTODY_REFUSED" in capsys.readouterr().err


@pytest.mark.parametrize(
    "mutation",
    [
        "duplicate",
        "case",
        "path",
        "digest",
        "size-bool",
        "size-negative",
        "oid",
        "commit",
        "extra-field",
    ],
)
def test_malformed_record_refuses_even_after_synthetic_repin(estate, monkeypatch, mutation):
    _, _, path, _, _, layout = estate
    assert run(estate) == 0
    value = json.loads(path.read_bytes())
    records = rows(value, layout)
    record = records[0]
    path_key = "path" if layout == "captured_sources" else "recovered_relative_path"
    if mutation == "duplicate":
        records.append(dict(record))
    elif mutation == "case":
        altered = dict(record)
        altered[path_key] = altered[path_key].upper()
        records.append(altered)
    elif mutation == "path":
        record[path_key] = "../outside.py"
    elif mutation == "digest":
        record["sha256"] = True
    elif mutation == "size-bool":
        record["size" if layout == "captured_sources" else "byte_count"] = True
    elif mutation == "size-negative":
        record["size" if layout == "captured_sources" else "byte_count"] = -1
    elif mutation == "oid":
        record["git_blob_oid" if layout == "captured_sources" else "git_blob"] = "3" * 40
    elif mutation == "commit":
        value["source_commit"] = "not-a-commit"
    else:
        record["unknown_authority"] = "current"
    path.write_text(json.dumps(value))
    repin(estate, monkeypatch)
    assert run(estate) == 2


def test_post_scan_recorded_source_change_refuses(estate, monkeypatch):
    source = estate[1]
    assert run(estate) == 0
    original = lints.run_lints

    def mutate(*args, **kwargs):
        results = original(*args, **kwargs)
        source.write_bytes(SOURCE + b"# changed after scan\n")
        return results

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert run(estate) == 2


def test_real_recorded_inventory_has_only_sources_not_failed_or_success_wrappers():
    root = lints.EVALUATOR_ROOT
    paths = lints.historical_source_paths(root)
    prefix = "omega_engine_atlas/015_pfp/021_recreated_demos_and_proposal_fidelity_evidence/docs/"
    assert not (root / prefix).exists()
    assert not any(path.startswith("omega_engine_atlas/015_pfp/") for path in paths)
