"""Two pre-existing pins close one interrupted-artifact custody gap, not a folder waiver."""

import hashlib
import json
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints


@pytest.fixture
def estate(tmp_path, monkeypatch):
    raw = tmp_path / "bundle/raw"
    raw.mkdir(parents=True)
    regular = raw / "pkg/judge_packet/checker.py"
    regular.parent.mkdir(parents=True)
    regular.write_bytes(b"from ..reference_solver import solve\n")
    extra = raw / "interrupted.txt"
    extra.write_bytes(b"retained interrupted diagnostic\n")
    manifest = tmp_path / "bundle/retained.json"
    manifest.write_text(
        json.dumps(
            {
                "retained_evidence": [
                    {
                        "stored": regular.relative_to(raw.parent).as_posix(),
                        "sha256": hashlib.sha256(regular.read_bytes()).hexdigest(),
                        "byte_length": regular.stat().st_size,
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    review = tmp_path / "review.json"
    review.write_text(
        json.dumps(
            {
                "source_pins": [
                    {
                        "path": extra.relative_to(tmp_path).as_posix(),
                        "sha256": hashlib.sha256(extra.read_bytes()).hexdigest(),
                        "bytes": extra.stat().st_size,
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    baseline = tmp_path / "baseline.json"
    baseline.write_text(
        json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}), encoding="utf-8"
    )
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    monkeypatch.setattr(lints, "HISTORICAL_REPLAY_CONFIGS", {})
    result = SimpleNamespace(
        root=tmp_path,
        regular=regular,
        extra=extra,
        manifest=manifest,
        review=review,
        raw=raw,
        baseline=baseline,
    )
    repin(result, monkeypatch)
    return result


def repin(estate, monkeypatch):
    manifest_relative = estate.manifest.relative_to(estate.root).as_posix()
    monkeypatch.setattr(
        lints,
        "HISTORICAL_MANIFEST_TREES",
        (
            (
                manifest_relative,
                hashlib.sha256(estate.manifest.read_bytes()).hexdigest(),
                "raw",
                "retained_composite",
            ),
        ),
    )
    monkeypatch.setattr(
        lints,
        "HISTORICAL_COMPOSITE_EXTRAS",
        {
            manifest_relative: (
                estate.review.relative_to(estate.root).as_posix(),
                hashlib.sha256(estate.review.read_bytes()).hexdigest(),
                estate.extra.relative_to(estate.root).as_posix(),
                estate.extra.relative_to(estate.root).as_posix(),
            )
        },
    )


def argv(estate):
    return [
        "--lint",
        "import_boundary",
        "--repo-root",
        str(estate.root),
        "--baseline",
        str(estate.baseline),
    ]


def test_complete_composite_scope_preserves_raw_and_live_findings(estate):
    assert lints.historical_source_paths(estate.root) == frozenset(
        {
            estate.regular.relative_to(estate.root).as_posix(),
            estate.extra.relative_to(estate.root).as_posix(),
        }
    )
    assert len(lints.run_lints(estate.root, ("import_boundary",))["import_boundary"]) == 1
    assert lints.main(argv(estate)) == 0
    live = estate.root / "live/judge_packet/checker.py"
    live.parent.mkdir(parents=True)
    live.write_bytes(estate.regular.read_bytes())
    assert lints.main(argv(estate)) == 1


@pytest.mark.parametrize(
    "mutation",
    ["regular", "extra", "review", "manifest", "missing-review", "missing-extra", "unexpected"],
)
def test_any_chain_or_inventory_mutation_is_a_typed_blocker(estate, mutation):
    if mutation.startswith("missing-"):
        target = estate.review if mutation == "missing-review" else estate.extra
        target.rename(estate.root / "outside.retained")
    elif mutation == "unexpected":
        (estate.raw / "new.txt").write_bytes(b"unregistered")
    else:
        target = getattr(estate, mutation)
        target.write_bytes(target.read_bytes() + b" ")
    assert lints.main(argv(estate)) == 2


def test_coherent_extra_and_review_rebinding_cannot_change_review_pin(estate):
    estate.extra.write_bytes(b"coherently changed")
    review = json.loads(estate.review.read_bytes())
    review["source_pins"][0].update(
        sha256=hashlib.sha256(estate.extra.read_bytes()).hexdigest(),
        bytes=estate.extra.stat().st_size,
    )
    estate.review.write_text(json.dumps(review), encoding="utf-8")
    with pytest.raises(lints.HistoricalCustodyError, match="review digest mismatch"):
        lints.historical_source_paths(estate.root)


@pytest.mark.parametrize(
    "mutation",
    [
        "duplicate",
        "missing",
        "bad-digest",
        "bool-size",
        "wrong-size",
        "wrong-object",
        "duplicate-json-key",
    ],
)
def test_bad_review_binding_remains_refused_even_with_synthetic_repin(
    estate, monkeypatch, mutation
):
    review = json.loads(estate.review.read_bytes())
    if mutation == "duplicate":
        review["source_pins"] *= 2
    elif mutation == "missing":
        review["source_pins"] = []
    elif mutation == "bad-digest":
        review["source_pins"][0]["sha256"] = "x" * 64
    elif mutation in {"bool-size", "wrong-size"}:
        review["source_pins"][0]["bytes"] = True if mutation == "bool-size" else 1
    elif mutation == "wrong-object":
        review = []
    if mutation == "duplicate-json-key":
        estate.review.write_bytes(b'{"source_pins":[],"source_pins":[]}')
    else:
        estate.review.write_text(json.dumps(review), encoding="utf-8")
    repin(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError):
        lints.historical_source_paths(estate.root)


def test_post_scan_composite_mutation_blocks_verdict_and_baseline(estate, monkeypatch, capsys):
    original = lints.run_lints
    baseline = estate.baseline.read_bytes()

    def mutate(root, names):
        result = original(root, names)
        estate.extra.write_bytes(b"after scan")
        return result

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert lints.main([*argv(estate), "--write-baseline"]) == 2
    assert estate.baseline.read_bytes() == baseline
    assert ": PASS" not in capsys.readouterr().out


def test_case_alias_cannot_duplicate_required_review_binding(estate, monkeypatch):
    review = json.loads(estate.review.read_bytes())
    alias = dict(review["source_pins"][0], path=review["source_pins"][0]["path"].upper())
    review["source_pins"].append(alias)
    estate.review.write_text(json.dumps(review), encoding="utf-8")
    repin(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError, match="duplicate composite"):
        lints.historical_source_paths(estate.root)


def test_required_composite_binding_cannot_be_silently_filtered_outside_subtree(
    estate, monkeypatch
):
    outside = estate.raw.parent / "outside.txt"
    estate.extra.rename(outside)
    estate.extra = outside
    review = json.loads(estate.review.read_bytes())
    review["source_pins"][0]["path"] = outside.relative_to(estate.root).as_posix()
    estate.review.write_text(json.dumps(review), encoding="utf-8")
    repin(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError, match="escapes reviewed subtree"):
        lints.historical_source_paths(estate.root)


def test_required_composite_binding_cannot_name_the_subtree_directory(estate, monkeypatch):
    estate.extra.rename(estate.root / "moved-outside.txt")
    estate.extra = estate.raw
    estate.review.write_text(
        json.dumps({"source_pins": [{"path": "bundle/raw", "sha256": "0" * 64, "bytes": 0}]}),
        encoding="utf-8",
    )
    repin(estate, monkeypatch)
    with pytest.raises(lints.HistoricalCustodyError, match="escapes reviewed subtree"):
        lints.historical_source_paths(estate.root)
