"""Exact original adaptation custody is not a failed/successful replay verdict."""

import hashlib
import json

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

SOURCE = b"from ..reference_solver import solve\n"


def inventory_pin(source, name="judge_packet/old.py"):
    bindings = {
        name: {
            "sha256": hashlib.sha256(source).hexdigest(),
            "git_blob": hashlib.sha1(
                b"blob " + str(len(source)).encode() + b"\0" + source, usedforsecurity=False
            ).hexdigest(),
        }
    }
    return hashlib.sha256(
        json.dumps(bindings, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


@pytest.fixture
def estate(tmp_path, monkeypatch):
    manifest = tmp_path / "bundle/capture_manifest.json"
    source = tmp_path / "bundle/adapted_sources/judge_packet/old.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(SOURCE)
    manifest.write_bytes(b'{"source_commit":"original-not-execution-evidence"}\n')
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    monkeypatch.setattr(lints, "HISTORICAL_REPLAY_CONFIGS", {})
    monkeypatch.setattr(
        lints,
        "HISTORICAL_MANIFEST_TREES",
        (
            (
                "bundle/capture_manifest.json",
                hashlib.sha256(manifest.read_bytes()).hexdigest(),
                "adapted_sources",
                "original_git_adaptations",
            ),
        ),
    )
    monkeypatch.setattr(
        lints,
        "HISTORICAL_ADAPTATION_INVENTORIES",
        {"bundle/capture_manifest.json": (1, inventory_pin(SOURCE))},
        raising=False,
    )
    return tmp_path, source, manifest, baseline


def run(estate):
    root, _, _, baseline = estate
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


def test_only_exact_adapted_sources_are_historical(estate, capsys):
    root, source, *_ = estate
    assert lints.historical_source_paths(root) == frozenset({source.relative_to(root).as_posix()})
    assert run(estate) == 0
    assert "HISTORICAL_ONLY" in capsys.readouterr().out
    wrapper = root / "bundle/judge_packet/failed_runner.py"
    wrapper.parent.mkdir()
    wrapper.write_bytes(SOURCE)
    assert run(estate) == 1


@pytest.mark.parametrize("mutation", ["source", "missing", "extra", "manifest", "case", "coherent"])
def test_original_inventory_cannot_be_resealed_from_changed_sources(estate, mutation):
    _, source, manifest, _ = estate
    assert run(estate) == 0
    if mutation == "missing":
        source.unlink()
    elif mutation == "extra":
        source.with_name("extra.py").write_bytes(SOURCE)
    elif mutation == "manifest":
        manifest.write_bytes(manifest.read_bytes() + b" ")
    elif mutation == "case":
        intermediate = source.with_name("temporary.py")
        source.rename(intermediate)
        intermediate.rename(source.with_name("OLD.py"))
    else:
        changed = SOURCE + b"# changed\n"
        source.write_bytes(changed)
        if mutation == "coherent":
            # A caller-controlled replacement inventory confers no authority;
            # the fixed reviewed original-Git inventory digest is outside it.
            manifest.write_text(json.dumps({"inventory_sha256": inventory_pin(changed)}))
    assert run(estate) == 2


@pytest.mark.parametrize(
    "binding",
    [
        None,
        (),
        (True, "a" * 64),
        (0, "a" * 64),
        (-1, "a" * 64),
        (1, "bad"),
        (2, inventory_pin(SOURCE)),
        (1, "0" * 64),
    ],
)
def test_malformed_or_mismatching_protected_inventory_refuses(estate, monkeypatch, binding):
    assert run(estate) == 0
    monkeypatch.setattr(
        lints, "HISTORICAL_ADAPTATION_INVENTORIES", {"bundle/capture_manifest.json": binding}
    )
    assert run(estate) == 2


def test_post_scan_change_refuses(estate, monkeypatch):
    assert run(estate) == 0
    original = lints.run_lints

    def mutate(*args, **kwargs):
        findings = original(*args, **kwargs)
        estate[1].write_bytes(SOURCE + b"# changed after scan\n")
        return findings

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert run(estate) == 2


def test_external_root_cannot_borrow_original_inventory(estate, monkeypatch):
    assert run(estate) == 0
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", estate[0] / "different")
    assert run(estate) == 1


def test_real_original_adaptations_do_not_admit_wrappers_or_promote_v3():
    root = lints.EVALUATOR_ROOT
    paths = lints.historical_source_paths(root)
    prefix = "omega_engine_atlas/015_pfp/021_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/original_recovery_v1/"
    assert not (root / prefix).exists()
    assert not any(path.startswith("omega_engine_atlas/015_pfp/") for path in paths)
