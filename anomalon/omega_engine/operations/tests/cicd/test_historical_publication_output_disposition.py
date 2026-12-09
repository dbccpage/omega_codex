"""Only exact manifest outputs are historical; current inputs and copies stay live."""

import hashlib
import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

SOURCE = b"from ..reference_solver import solve\n"


@pytest.fixture
def estate(tmp_path, monkeypatch):
    paper = tmp_path / "paper"
    folder = paper / "publication/review"
    source = folder / "judge_packet/checker.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(SOURCE)
    manifest = folder / "manifest.json"
    manifest.write_text(
        json.dumps(
            {
                "schema": "pfp.publication-collection.v1",
                "status": "author-review; not deposited",
                "inputs": {"current/judge_packet/checker.py": hashlib.sha256(SOURCE).hexdigest()},
                "outputs": {
                    "publication/review/judge_packet/checker.py": hashlib.sha256(SOURCE).hexdigest()
                },
            }
        ),
        encoding="utf-8",
    )
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    monkeypatch.setattr(lints, "HISTORICAL_REPLAY_CONFIGS", {})
    item = (tmp_path, paper, folder, source, manifest, baseline)
    repin(item, monkeypatch)
    return item


def repin(estate, monkeypatch):
    root, _, _, _, manifest, _ = estate
    monkeypatch.setattr(
        lints,
        "HISTORICAL_MANIFEST_TREES",
        (
            (
                manifest.relative_to(root).as_posix(),
                hashlib.sha256(manifest.read_bytes()).hexdigest(),
                "publication/review",
                "publication_outputs",
            ),
        ),
    )


def run(estate):
    root, *_, baseline = estate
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


def test_only_output_file_receives_historical_handling(estate, capsys):
    root, _, _, source, _, _ = estate
    assert lints.historical_source_paths(root) == frozenset({source.relative_to(root).as_posix()})
    assert len(lints.run_lints(root, ("import_boundary",))["import_boundary"]) == 1
    assert run(estate) == 0
    assert "historical_source_bytes_verified=1" in capsys.readouterr().out


@pytest.mark.parametrize("location", ["input", "copy", "wrapper"])
def test_inputs_unlisted_copies_and_root_wrappers_stay_live(estate, location, capsys):
    _, paper, folder, _, _, _ = estate
    assert run(estate) == 0
    path = (
        paper / "current/judge_packet/checker.py"
        if location == "input"
        else folder / "unlisted/judge_packet/checker.py"
        if location == "copy"
        else folder / "judge_packet/replay.py"
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(SOURCE)
    assert run(estate) == 1
    assert f"NEW {path.relative_to(estate[0]).as_posix()}::" in capsys.readouterr().out


def test_unlisted_compile_log_is_not_admitted_or_required_to_match(estate):
    root, _, folder, source, _, _ = estate
    (folder / "compile.log").write_bytes(b"unmanifested retained build log\n")
    assert lints.historical_source_paths(root) == frozenset({source.relative_to(root).as_posix()})
    assert run(estate) == 0


@pytest.mark.parametrize("mutation", ["source", "manifest", "missing", "coherent", "crlf"])
def test_changed_registered_bytes_refuse(estate, mutation, capsys):
    _, _, _, source, manifest, _ = estate
    assert run(estate) == 0
    if mutation == "manifest":
        manifest.write_bytes(manifest.read_bytes() + b" ")
    elif mutation == "missing":
        source.unlink()
    else:
        source.write_bytes(
            SOURCE.replace(b"\n", b"\r\n") if mutation == "crlf" else SOURCE + b"# changed\n"
        )
        if mutation == "coherent":
            value = json.loads(manifest.read_bytes())
            value["outputs"]["publication/review/judge_packet/checker.py"] = hashlib.sha256(
                source.read_bytes()
            ).hexdigest()
            manifest.write_text(json.dumps(value))
    assert run(estate) == 2
    assert "HISTORICAL_CUSTODY_REFUSED" in capsys.readouterr().err


@pytest.mark.parametrize(
    "mutation",
    ["schema", "status", "empty", "inputs-only", "digest", "case", "escape", "sibling", "self"],
)
def test_invalid_output_scope_refuses_even_with_synthetic_repin(estate, monkeypatch, mutation):
    _, _, _, _, manifest, _ = estate
    assert run(estate) == 0
    value = json.loads(manifest.read_bytes())
    key = next(iter(value["outputs"]))
    digest = value["outputs"][key]
    if mutation in ("schema", "status"):
        value[mutation] = "changed authority"
    elif mutation == "empty":
        value["outputs"] = {}
    elif mutation == "inputs-only":
        del value["outputs"]
    elif mutation == "digest":
        value["outputs"][key] = True
    elif mutation == "case":
        value["outputs"][key.upper()] = digest
    elif mutation == "escape":
        value["outputs"]["publication/review/../outside.py"] = digest
    elif mutation == "sibling":
        value["outputs"]["publication/review2/checker.py"] = digest
    else:
        value["outputs"]["publication/review/manifest.json"] = hashlib.sha256(
            manifest.read_bytes()
        ).hexdigest()
    manifest.write_text(json.dumps(value))
    repin(estate, monkeypatch)
    assert run(estate) == 2


def test_post_scan_registered_mutation_refuses(estate, monkeypatch):
    source = estate[3]
    assert run(estate) == 0
    original = lints.run_lints

    def mutate(*args, **kwargs):
        results = original(*args, **kwargs)
        source.write_bytes(SOURCE + b"# changed after scan\n")
        return results

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert run(estate) == 2


def test_real_publication_outputs_are_exact_and_inputs_remain_live():
    root = lints.EVALUATOR_ROOT
    paper = Path("omega_engine_atlas/015_pfp")
    verified = lints.historical_source_paths(root)
    assert not (root / paper).exists()
    assert not any(path.startswith("omega_engine_atlas/015_pfp/") for path in verified)
    assert not any(path.endswith("/compile.log") for path in verified)
