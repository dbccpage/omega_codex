"""Additional reviewed manifest formats preserve live findings and strict custody."""

import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

SOURCE = b"from ..reference_solver import solve\n"


@pytest.fixture(params=["digests", "sized", "retained"])
def estate(request, tmp_path, monkeypatch):
    subtree = tmp_path / "bundle/snapshot"
    source = subtree / "pkg/judge_packet/checker.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(SOURCE)
    relative = source.relative_to(subtree).as_posix()
    digest = hashlib.sha256(SOURCE).hexdigest()
    if request.param == "digests":
        manifest = {"files": {relative: digest}}
    elif request.param == "sized":
        manifest = {"files": {"snapshot/" + relative: {"sha256": digest, "bytes": len(SOURCE)}}}
    else:
        manifest = {
            "retained_evidence": [
                {
                    "stored": "snapshot/" + relative,
                    "sha256": digest,
                    "bytes": len(SOURCE),
                    "byte_length": len(SOURCE),
                }
            ]
        }
    path = subtree.parent / "manifest.json"
    path.write_text(json.dumps(manifest), encoding="utf-8")
    baseline = tmp_path / "baseline.json"
    baseline.write_text(
        json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}), encoding="utf-8"
    )
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    monkeypatch.setattr(lints, "HISTORICAL_REPLAY_CONFIGS", {})
    item = SimpleNamespace(
        root=tmp_path,
        source=source,
        subtree=subtree,
        manifest=path,
        baseline=baseline,
        layout=request.param,
    )
    repin(item, monkeypatch)
    return item


def repin(estate, monkeypatch):
    monkeypatch.setattr(
        lints,
        "HISTORICAL_MANIFEST_TREES",
        (
            (
                estate.manifest.relative_to(estate.root).as_posix(),
                hashlib.sha256(estate.manifest.read_bytes()).hexdigest(),
                "snapshot",
                estate.layout,
            ),
        ),
    )


def argv(estate):
    return [
        "--lint",
        "import_boundary",
        "--repo-root",
        str(estate.root),
        "--baseline",
        str(estate.baseline),
        "--report",
    ]


def test_raw_findings_remain_and_only_exact_subtree_is_historical(estate, capsys):
    expected = estate.source.relative_to(estate.root).as_posix()
    assert lints.historical_source_paths(estate.root) == frozenset({expected})
    assert len(lints.run_lints(estate.root, ("import_boundary",))["import_boundary"]) == 1
    assert lints.main(argv(estate)) == 0
    assert "historical_source_bytes_verified=1" in capsys.readouterr().out
    live = estate.root / "current/judge_packet/checker.py"
    live.parent.mkdir(parents=True)
    live.write_bytes(SOURCE)
    wrapper = estate.subtree.parent / "judge_packet/replay.py"
    wrapper.parent.mkdir()
    wrapper.write_bytes(SOURCE)
    assert lints.main(argv(estate)) == 1
    output = capsys.readouterr().out
    assert "NEW current/judge_packet/checker.py" in output
    assert "NEW bundle/judge_packet/replay.py" in output


@pytest.mark.parametrize("mutation", ["source", "manifest", "missing", "extra", "crlf"])
def test_byte_or_inventory_changes_block_instead_of_exempting(estate, mutation, capsys):
    if mutation == "source":
        estate.source.write_bytes(SOURCE + b"# changed\n")
    elif mutation == "manifest":
        estate.manifest.write_bytes(estate.manifest.read_bytes() + b" ")
    elif mutation == "missing":
        estate.source.rename(estate.root / "outside-snapshot.py")
    elif mutation == "extra":
        (estate.subtree / "extra.py").write_bytes(b"# unregistered\n")
    else:
        estate.source.write_bytes(SOURCE.replace(b"\n", b"\r\n"))
    assert lints.main(argv(estate)) == 2
    captured = capsys.readouterr()
    assert "HISTORICAL_CUSTODY_REFUSED" in captured.err and ": PASS" not in captured.out


def test_coherent_manifest_and_source_mutation_cannot_change_pin(estate):
    estate.source.write_bytes(SOURCE + b"# coherently rebound\n")
    manifest = json.loads(estate.manifest.read_bytes())
    digest = hashlib.sha256(estate.source.read_bytes()).hexdigest()
    if estate.layout == "digests":
        key = next(iter(manifest["files"]))
        manifest["files"][key] = digest
    elif estate.layout == "sized":
        next(iter(manifest["files"].values())).update(
            sha256=digest, bytes=estate.source.stat().st_size
        )
    else:
        manifest["retained_evidence"][0].update(
            sha256=digest,
            bytes=estate.source.stat().st_size,
            byte_length=estate.source.stat().st_size,
        )
    estate.manifest.write_text(json.dumps(manifest), encoding="utf-8")
    with pytest.raises(lints.HistoricalCustodyError, match="manifest digest mismatch"):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize("payload", [b'{"files":{},"files":{}}', b"[]", b'{"files":true}'])
def test_malformed_or_duplicate_manifest_is_refused_even_if_pinned(estate, monkeypatch, payload):
    estate.manifest.write_bytes(payload)
    repin(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize("target", ["source", "manifest", "subtree"])
def test_every_boundary_refuses_reparse_metadata(estate, monkeypatch, target):
    selected = getattr(estate, target)
    original = Path.lstat

    def reparse(path, *args, **kwargs):
        metadata = original(path, *args, **kwargs)
        return (
            SimpleNamespace(st_mode=metadata.st_mode, st_file_attributes=1024)
            if path == selected
            else metadata
        )

    monkeypatch.setattr(Path, "lstat", reparse)
    with pytest.raises(lints.HistoricalCustodyError, match="reparse"):
        lints.historical_source_paths(estate.root)


def test_post_scan_mutation_blocks_before_verdict_or_baseline_write(estate, monkeypatch, capsys):
    original = lints.run_lints
    before = estate.baseline.read_bytes()

    def mutate(root, names):
        result = original(root, names)
        estate.source.write_bytes(SOURCE + b"# after scan\n")
        return result

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert lints.main([*argv(estate), "--write-baseline"]) == 2
    assert estate.baseline.read_bytes() == before
    assert ": PASS" not in capsys.readouterr().out


def test_external_scan_does_not_inherit_additional_dispositions(estate):
    assert lints.historical_source_paths(estate.subtree) == frozenset()


@pytest.mark.parametrize(
    "bad", ["../outside.py", "a\\b.py", "pkg//x.py", "AUX.py", "pkg/file.py:stream"]
)
def test_new_layouts_keep_strict_manifest_paths(estate, monkeypatch, bad):
    digest = hashlib.sha256(SOURCE).hexdigest()
    if estate.layout == "digests":
        manifest = {"files": {bad: digest}}
    elif estate.layout == "sized":
        manifest = {"files": {bad: {"sha256": digest, "bytes": len(SOURCE)}}}
    else:
        manifest = {"retained_evidence": [{"stored": bad, "sha256": digest, "bytes": len(SOURCE)}]}
    estate.manifest.write_text(json.dumps(manifest), encoding="utf-8")
    repin(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError, match="non-canonical"):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize("size", [True, -1, "1", None, 1])
def test_sized_records_reject_coercion_or_wrong_length(estate, monkeypatch, size):
    manifest = json.loads(estate.manifest.read_bytes())
    if estate.layout == "digests":
        # The digest-only format must reject a foreign object/size record,
        # rather than silently adopting another layout's interpretation.
        key = next(iter(manifest["files"]))
        manifest["files"][key] = {"sha256": hashlib.sha256(SOURCE).hexdigest(), "bytes": size}
    else:
        record = (
            next(iter(manifest["files"].values()))
            if estate.layout == "sized"
            else manifest["retained_evidence"][0]
        )
        record["bytes"] = size
    estate.manifest.write_text(json.dumps(manifest), encoding="utf-8")
    repin(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize(
    "descriptor",
    [None, "abcd", (), ("a", "b", "c"), ("a", None, "b", "digests"), ("a", "0" * 64, "b", [])],
)
def test_malformed_protected_descriptors_fail_with_typed_refusal(estate, monkeypatch, descriptor):
    monkeypatch.setattr(lints, "HISTORICAL_MANIFEST_TREES", (descriptor,))
    with pytest.raises(lints.HistoricalCustodyError):
        lints.historical_source_paths(estate.root)
