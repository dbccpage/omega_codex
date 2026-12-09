"""Historical byte identity changes reporting scope, never live lint predicates."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

SOURCE = "from ..reference_" + "solver import solve\nHOST = '" + "openrouter" + ".ai'\n"


def test_relocated_pilot_dispositions_are_retired_and_pins_preserved():
    """External corpus ownership cannot silently exempt current local code."""
    archive = Path(lints.__file__).with_name("retired_pilot_dispositions.json")
    record = json.loads(archive.read_text(encoding="utf-8"))
    assert record["schema"] == "omega.local_ci.retired_pilot_dispositions.v1"
    assert record["authority_effect"] == "None"
    assert record["destination_path"] == "pilots/anomalon_woland/"
    assert len(record["replay_configs"]) == 20
    assert len(record["manifest_trees"]) == 5
    merged_archive = lints.EVALUATOR_ROOT / (
        "anomalon/omega_engine/operations/receipts/relocated_pilot_lint_registrations_20261110.json"
    )
    merged_record = json.loads(merged_archive.read_text(encoding="utf-8"))
    assert record["replay_configs"] == merged_record["replay_configs"]
    assert record["manifest_trees"] == merged_record["manifest_trees"]
    assert record["replay_configs"]["c005_dev_typed_witness_v3"] == (
        "ebf9cda2490d5cb2a48d0c8868dcc7f71623b0451f8f0ae79b048e4bc552ed6e"
    )
    assert not lints.HISTORICAL_REPLAY_CONFIGS
    assert not lints.HISTORICAL_MANIFEST_TREES
    assert lints.historical_source_paths(lints.EVALUATOR_ROOT) == frozenset()


@pytest.fixture
def estate(tmp_path, monkeypatch):
    artifact = tmp_path / lints.HISTORICAL_SNAPSHOT_PARENT / "fixture"
    snapshot = artifact / "source_snapshot"
    source = snapshot / "pkg/judge_packet/checker.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(SOURCE.encode())
    config = artifact / "config.json"
    config.write_bytes(
        json.dumps(
            {
                "sources": {
                    source.relative_to(snapshot).as_posix(): hashlib.sha256(
                        source.read_bytes()
                    ).hexdigest()
                }
            }
        ).encode()
        + b"\n"
    )
    baseline = tmp_path / "baseline.json"
    baseline.write_text(
        json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}), encoding="utf-8"
    )
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    # This fixture isolates the original config/source_snapshot format. The
    # additional manifest formats have their own fail-closed fixture battery.
    monkeypatch.setattr(lints, "HISTORICAL_MANIFEST_TREES", ())
    monkeypatch.setattr(
        lints,
        "HISTORICAL_REPLAY_CONFIGS",
        {"fixture": hashlib.sha256(config.read_bytes()).hexdigest()},
    )
    return SimpleNamespace(
        root=tmp_path,
        artifact=artifact,
        snapshot=snapshot,
        source=source,
        config=config,
        baseline=baseline,
    )


def _argv(estate):
    return [
        "--lint",
        "all",
        "--repo-root",
        str(estate.root),
        "--baseline",
        str(estate.baseline),
        "--report",
    ]


def _repin_fixture_config(estate, monkeypatch):
    """Only synthetic schemas use an injected pin; production pins are evaluator bytes."""
    monkeypatch.setattr(
        lints,
        "HISTORICAL_REPLAY_CONFIGS",
        {"fixture": hashlib.sha256(estate.config.read_bytes()).hexdigest()},
    )


def test_valid_history_stays_raw_and_is_reported_separately(estate, capsys):
    raw = lints.run_lints(estate.root, ("import_boundary", "provider_path"))
    assert len(raw["import_boundary"]) == len(raw["provider_path"]) == 1
    expected = estate.source.relative_to(estate.root).as_posix()
    assert lints.historical_source_paths(estate.root) == frozenset({expected})
    assert lints.main(_argv(estate)) == 0
    output = capsys.readouterr().out
    assert "verified_files=1" in output and "fresh_execution=NOT_CLAIMED" in output
    assert "findings=1 baseline=0 new=0 burned_down=0 historical_source_bytes_verified=1" in output
    assert "HISTORICAL_SOURCE_BYTES_VERIFIED " + expected in output
    assert lints.run_lints(estate.root, ("import_boundary", "provider_path")) == raw


def test_identical_live_copy_keeps_every_violation_active(estate, capsys):
    live = estate.root / "active/judge_packet/checker.py"
    live.parent.mkdir(parents=True)
    live.write_bytes(estate.source.read_bytes())
    assert lints.main(_argv(estate)) == 1
    output = capsys.readouterr().out
    assert "NEW active/judge_packet/checker.py::imports" in output
    assert "NEW active/judge_packet/checker.py::raw_" in output
    assert "new=1" in output


def test_unregistered_snapshot_copy_cannot_inherit_a_disposition(estate, capsys):
    unregistered = (
        estate.root
        / lints.HISTORICAL_SNAPSHOT_PARENT
        / "unregistered_failed_attempt/source_snapshot/pkg/judge_packet/checker.py"
    )
    unregistered.parent.mkdir(parents=True)
    unregistered.write_bytes(estate.source.read_bytes())
    assert lints.main(_argv(estate)) == 1
    output = capsys.readouterr().out
    assert "NEW " + unregistered.relative_to(estate.root).as_posix() in output


def test_source_mutation_blocks_instead_of_receiving_disposition(estate, capsys):
    estate.source.write_bytes(estate.source.read_bytes() + b"# altered\n")
    assert lints.main(_argv(estate)) == 2
    captured = capsys.readouterr()
    assert "historical source digest mismatch" in captured.err
    assert "import_boundary: PASS" not in captured.out


def test_coherent_source_and_manifest_rebinding_fails_protected_config_pin(estate, capsys):
    estate.source.write_bytes(estate.source.read_bytes() + b"# coherently altered\n")
    config = json.loads(estate.config.read_bytes())
    key = next(iter(config["sources"]))
    config["sources"][key] = hashlib.sha256(estate.source.read_bytes()).hexdigest()
    estate.config.write_bytes(json.dumps(config).encode())
    assert lints.main(_argv(estate)) == 2
    assert "historical config digest mismatch" in capsys.readouterr().err


def test_raw_crlf_conversion_is_not_byte_identity(estate):
    estate.source.write_bytes(estate.source.read_bytes().replace(b"\n", b"\r\n"))
    with pytest.raises(lints.HistoricalCustodyError, match="source digest mismatch"):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize("missing", ["artifact", "source", "config"])
def test_missing_registered_bytes_block_even_without_a_matching_lint(estate, missing, capsys):
    target = getattr(estate, missing)
    target.rename(target.with_name(target.name + ".retained_outside_admission"))
    argv = [
        "--lint",
        "run_roots",
        "--repo-root",
        str(estate.root),
        "--baseline",
        str(estate.baseline),
    ]
    assert lints.main(argv) == 2
    assert "HISTORICAL_CUSTODY_REFUSED" in capsys.readouterr().err


@pytest.mark.parametrize("relative", [".git/ignored.pyc", "__pycache__/extra.pyc", "pkg/extra.pyc"])
def test_extra_pruned_or_ignored_file_is_not_omitted_from_custody(estate, relative):
    extra = estate.snapshot / relative
    extra.parent.mkdir(exist_ok=True)
    extra.write_bytes(b"not in retained manifest")
    with pytest.raises(lints.HistoricalCustodyError, match="inventory mismatch"):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize(
    "payload",
    [
        b'{"sources":{},"sources":{}}',
        b'{"sources":{"same.py":"a","same.py":"b"}}',
    ],
)
def test_duplicate_manifest_keys_are_refused_even_with_matching_config_pin(
    estate, monkeypatch, payload
):
    estate.config.write_bytes(payload)
    _repin_fixture_config(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError, match="duplicate"):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize(
    "path",
    [
        "../escape.py",
        "/absolute.py",
        "C:/drive.py",
        "a\\b.py",
        "a//b.py",
        "a/./b.py",
        "a/../b.py",
        "a./b.py",
        "a /b.py",
        "a/b.py:stream",
        "CON.py",
        "a/LPT1",
        "a/line\nb.py",
    ],
)
def test_noncanonical_manifest_paths_are_refused(estate, monkeypatch, path):
    estate.config.write_bytes(json.dumps({"sources": {path: "0" * 64}}).encode())
    _repin_fixture_config(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError, match="non-canonical"):
        lints.historical_source_paths(estate.root)


def test_case_colliding_manifest_paths_are_refused(estate, monkeypatch):
    estate.config.write_bytes(
        json.dumps({"sources": {"A.py": "0" * 64, "a.py": "0" * 64}}).encode()
    )
    _repin_fixture_config(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError, match="case-colliding"):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize("target_name", ["root", "artifact", "snapshot", "source", "config"])
def test_reparse_metadata_blocks_every_boundary(estate, monkeypatch, target_name):
    target = getattr(estate, target_name)
    original = Path.lstat

    def lstat(path, *args, **kwargs):
        metadata = original(path, *args, **kwargs)
        if path == target:
            return SimpleNamespace(st_mode=metadata.st_mode, st_file_attributes=1024)
        return metadata

    monkeypatch.setattr(Path, "lstat", lstat)
    with pytest.raises(lints.HistoricalCustodyError, match="reparse"):
        lints.historical_source_paths(estate.root)


def test_post_scan_mutation_blocks_before_any_pass_is_reported(estate, monkeypatch, capsys):
    original = lints.run_lints

    def mutate_after_scan(root, names):
        result = original(root, names)
        estate.source.write_bytes(estate.source.read_bytes() + b"# post-scan mutation\n")
        return result

    monkeypatch.setattr(lints, "run_lints", mutate_after_scan)
    assert lints.main(_argv(estate)) == 2
    captured = capsys.readouterr()
    assert "source digest mismatch" in captured.err
    assert ": PASS" not in captured.out


def test_integrity_refusal_precedes_baseline_write(estate):
    original = estate.baseline.read_bytes()
    estate.source.write_bytes(b"changed")
    assert lints.main([*_argv(estate), "--write-baseline"]) == 2
    assert estate.baseline.read_bytes() == original


def test_external_scan_never_inherits_evaluator_dispositions(estate, capsys):
    external = estate.root / "external"
    source = external / "pkg/judge_packet/checker.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(estate.source.read_bytes())
    assert lints.historical_source_paths(external) == frozenset()
    assert (
        lints.main(
            [
                "--lint",
                "import_boundary",
                "--repo-root",
                str(external),
                "--baseline",
                str(estate.baseline),
            ]
        )
        == 1
    )
    assert "NEW pkg/judge_packet/checker.py" in capsys.readouterr().out


def test_parent_alias_cannot_receive_a_disposition(estate):
    alias = estate.root / "source_child" / ".."
    (estate.root / "source_child").mkdir()
    with pytest.raises(lints.HistoricalCustodyError, match="parent traversal"):
        lints.historical_source_paths(alias)
