"""Pinned historical quotations leave maintained prose and baseline limits live."""

import hashlib
import json
from collections import Counter

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

CLAIM = b"RFC8785 conformance\n"
QUOTE = b"## Historical quotation (not adopted)\n" + CLAIM + b"\n"
END = b"## Maintained text\n"


@pytest.fixture
def estate(tmp_path, monkeypatch):
    source = tmp_path / "review.md"
    source.write_bytes(QUOTE + END + b"Current bounded review.\n")
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    descriptor = (
        "review.md",
        "## Historical quotation (not adopted)",
        "## Maintained text",
        hashlib.sha256(QUOTE).hexdigest(),
        1,
        "retained quotation, not current authority",
    )
    monkeypatch.setattr(lints, "REVIEWED_CONTEXT_ROOT", tmp_path)
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", ())
    monkeypatch.setattr(lints, "REVIEWED_QUOTATION_REGIONS", (descriptor,), raising=False)
    result = tmp_path, source, baseline, descriptor
    assert run(result) == 0
    return result


def run(estate):
    root, _, baseline, _ = estate
    return lints.main(
        [
            "--repo-root",
            str(root),
            "--lint",
            "canonical_json_claim",
            "--baseline",
            str(baseline),
            "--report",
        ]
    )


def test_exact_quotation_is_retained_and_labelled(estate, capsys):
    root, _, _, _ = estate
    assert len(lints.run_lints(root, ("canonical_json_claim",))["canonical_json_claim"]) == 1
    assert run(estate) == 0
    output = capsys.readouterr().out
    assert "findings=1" in output and "reviewed_nonexecuting_context=1" in output
    assert "REVIEWED_NONEXECUTING_CONTEXT review.md::" in output


def test_new_maintained_claim_stays_blocking_even_with_old_quote_baseline(estate, capsys):
    _, source, baseline, _ = estate
    baseline.write_text(
        json.dumps(
            {
                "schema": lints.BASELINE_SCHEMA,
                "lints": {"canonical_json_claim": {f"review.md::{lints.CLAIM_DETAIL}": 1}},
            }
        )
    )
    source.write_bytes(source.read_bytes() + CLAIM)
    assert run(estate) == 1
    assert "new=1" in capsys.readouterr().out


def test_benign_maintained_update_does_not_require_repinning_quotation(estate):
    _, source, _, _ = estate
    source.write_bytes(source.read_bytes() + b"New bounded observation.\n")
    assert run(estate) == 0


def test_context_counts_also_debit_old_baseline_headroom(capsys):
    key = f"review.md::{lints.CLAIM_DETAIL}"
    results = {
        "canonical_json_claim": [
            lints.Finding("canonical_json_claim", "review.md", lints.CLAIM_DETAIL),
            lints.Finding("canonical_json_claim", "review.md", lints.CLAIM_DETAIL),
        ]
    }
    assert (
        lints._report_one_lint(
            "canonical_json_claim",
            results,
            {"canonical_json_claim": {key: 1}},
            True,
            reviewed_contexts={"canonical_json_claim": Counter({key: 1})},
        )
        is True
    )
    assert "new=1" in capsys.readouterr().out


def test_preexisting_live_allowance_is_preserved_but_not_expanded(estate, monkeypatch, capsys):
    _, source, baseline, descriptor = estate
    quote = b"## Historical quotation (not adopted)\n" + CLAIM * 3 + b"\n"
    source.write_bytes(quote + END + CLAIM)
    updated = list(descriptor)
    updated[3:5] = [hashlib.sha256(quote).hexdigest(), 3]
    monkeypatch.setattr(lints, "REVIEWED_QUOTATION_REGIONS", (tuple(updated),))
    baseline.write_text(
        json.dumps(
            {
                "schema": lints.BASELINE_SCHEMA,
                "lints": {"canonical_json_claim": {f"review.md::{lints.CLAIM_DETAIL}": 4}},
            }
        )
    )
    assert run(estate) == 0
    output = capsys.readouterr().out
    assert "REVIEWED_NONEXECUTING_CONTEXT review.md::" in output
    assert "ACTIVE_CONTEXT_REMAINDER review.md::" in output
    source.write_bytes(source.read_bytes() + CLAIM)
    assert run(estate) == 1
    assert "new=1" in capsys.readouterr().out


@pytest.mark.parametrize(
    "mutation",
    ["quote", "authority", "boundary", "boundary-prefix", "duplicate", "missing", "crlf"],
)
def test_changed_quotation_or_boundary_refuses(estate, mutation, capsys):
    _, source, _, _ = estate
    raw = source.read_bytes()
    if mutation == "quote":
        raw = raw.replace(CLAIM, CLAIM + b"changed\n")
    elif mutation == "authority":
        raw = raw.replace(b"not adopted", b"current authority")
    elif mutation == "boundary":
        raw = raw.replace(END, b"## Different boundary\n")
    elif mutation == "boundary-prefix":
        raw = raw.replace(END, END.rstrip(b"\n") + b" changed\n")
    elif mutation == "duplicate":
        raw += END
    elif mutation == "missing":
        source.unlink()
    else:
        raw = raw.replace(b"\n", b"\r\n")
    if mutation != "missing":
        source.write_bytes(raw)
    assert run(estate) == 2
    assert "REVIEWED_CONTEXT_REFUSED" in capsys.readouterr().err


def test_unregistered_quotation_copy_does_not_receive_handling(estate, capsys):
    root, source, _, _ = estate
    (root / "copy.md").write_bytes(source.read_bytes())
    assert run(estate) == 1
    assert "NEW copy.md::" in capsys.readouterr().out


def test_overlapping_regions_cannot_double_discount(estate, monkeypatch):
    *_, descriptor = estate
    monkeypatch.setattr(lints, "REVIEWED_QUOTATION_REGIONS", (descriptor, descriptor))
    assert run(estate) == 2


def test_post_scan_maintained_text_mutation_is_refused(estate, monkeypatch):
    _, source, _, _ = estate
    original = lints.run_lints

    def mutate(*args, **kwargs):
        result = original(*args, **kwargs)
        source.write_bytes(source.read_bytes() + CLAIM)
        return result

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert run(estate) == 2


@pytest.mark.parametrize(
    "index,value", [(0, "../review.md"), (1, ""), (2, ""), (3, "bad"), (4, True), (4, 2), (5, "")]
)
def test_malformed_or_miscounted_region_refuses(estate, monkeypatch, index, value):
    *_, descriptor = estate
    modified = list(descriptor)
    modified[index] = value
    monkeypatch.setattr(lints, "REVIEWED_QUOTATION_REGIONS", (tuple(modified),))
    assert run(estate) == 2


def test_real_historical_regions_have_exact_pins_and_raw_counts():
    assert hasattr(lints, "reviewed_quotation_counts")
    root = lints.REVIEWED_CONTEXT_ROOT
    paths = [descriptor[0] for descriptor in lints.REVIEWED_QUOTATION_REGIONS]
    results = {"canonical_json_claim": lints.lint_canonical_json_claim(root, paths)}
    counts, sources = lints.reviewed_quotation_counts(root, ("canonical_json_claim",), results)
    assert counts == {}
    assert sources == {}
