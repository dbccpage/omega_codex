"""Preserved diagnostic/API labels and bounded references are not conformance assertions."""

import hashlib
import json
import re

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

ROWS = (
    ("anomalon/omega_engine/pfp/domain/services/canonical.py", 7),
    ("SCORING.md", 1),
    ("tests/e2e_symbol_game_suite/test_tier4_real_world_application.py", 1),
    ("omega_engine/crates_rs/" + "j" + "cs_subset.rs", 1),
    ("omega_engine/crates_rs/omega_symbol_game/src/invoke/wire.rs", 2),
    ("omega_engine/crates_rs/omega_symbol_game_runtime/src/" + "j" + "cs.rs", 1),
    ("anomalon/omega_engine/pfp/infrastructure/serialization/" + "rfc" + "8785.py", 2),
    ("anomalon/omega_engine/pfp/domain/shared_kernel/canonical.py", 1),
    ("anomalon/omega_engine/pfp/tests/test_canonical_claims.py", 4),
    ("anomalon/omega_engine/pfp/tests/test_" + "rfc" + "8785_parity.py", 6),
    ("anomalon/omega_engine/pfp/tests/test_pfp_r51_05_encoder_shared_subset.py", 2),
    ("anomalon/omega_engine/pfp/tests/test_omega_canonical_v1_packet_sealer.py", 2),
    ("anomalon/omega_engine/operations/domain/claim_hygiene/enums.py", 1),
    ("anomalon/omega_engine/operations/use_cases/claim_hygiene/lint_documents.py", 2),
    ("anomalon/omega_engine/operations/tests/claim_hygiene/test_readme_linter.py", 3),
    ("anomalon/omega_engine/operads/tests/unit/test_typed_workflow_wire.py", 1),
    ("tests/audit_fixtures/test_diagnostic_views.py", 3),
)


W01_COMPATIBILITY = (
    ("omega_engine/crates_rs/omega_symbol_game/src/context/admission.rs", 1, 18),
    ("omega_engine/crates_rs/omega_woland/src/abstention_receipt.rs", 24, 92),
    ("omega_engine_woland/domain/debate/hella.py", 17, 79),
    ("omega_engine_woland/tests/test_test4_descent_gate.py", 2, 143),
)


RETIRED_CONTEXTS = (
    "anomalon/omega_engine/ppo/architecture_review/19_review_toc_and_grade.md",
    "anomalon/omega_engine/ppo/architecture_review/21_normal_form_inventory_and_quotient_laws.md",
    "anomalon/omega_engine/ppo/architecture_review/22_normal_form_quotient_descent.md",
    "anomalon/omega_engine/ppo/architecture_review/23_cross_language_conformance.md",
    "anomalon/omega_engine/ppo/architecture_review/24_sqlite_evidence_verification.md",
    "anomalon/omega_engine/ppo/architecture_review/25_system_mathematical_synthesis.md",
    "anomalon/omega_engine/ppo/architecture_review/51_pfp_runtime_and_prompt_review.md",
    "omega_engine_education/documentation/022_state_of_documentaion.md",
    "omega_engine_education/documentation/024_state_of_documentaion.md",
    "omega_engine_education/documentation/026_state_of_documentaion.md",
    "anomalon/omega_engine/operads/domain/anti_skills/research_papers.py",
    "anomalon/omega_engine/operads/structurebench/evaluator.py",
    "anomalon/omega_engine/pfp/domain/canonical.py",
)


@pytest.mark.parametrize("relative", RETIRED_CONTEXTS)
def test_retired_context_cannot_exempt_reintroduced_claims(tmp_path, monkeypatch, relative):
    descriptors = tuple(
        row for row in lints.REVIEWED_NONEXECUTING_CONTEXTS if row[0] == relative
    )
    assert descriptors == ()
    path = tmp_path / relative
    path.parent.mkdir(parents=True)
    path.write_bytes(b"# RFC " + b"8785 full implementation conformance\n")
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "REVIEWED_CONTEXT_ROOT", tmp_path)
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", descriptors)
    monkeypatch.setattr(lints, "REVIEWED_QUOTATION_REGIONS", ())
    assert lints.main([
        "--repo-root", str(tmp_path), "--lint", "canonical_json_claim",
        "--baseline", str(baseline),
    ]) == 1


@pytest.fixture(params=ROWS + tuple((path, count) for path, count, _ in W01_COMPATIBILITY))
def estate(tmp_path, monkeypatch, request):
    relative, count = request.param
    raw = (lints.EVALUATOR_ROOT / relative).read_bytes()
    descriptors = tuple(
        item for item in lints.REVIEWED_NONEXECUTING_CONTEXTS if item[0] == relative
    )
    assert len(descriptors) == 1 and descriptors[0][4] == count
    path = tmp_path / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "REVIEWED_CONTEXT_ROOT", tmp_path)
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", descriptors)
    monkeypatch.setattr(lints, "REVIEWED_QUOTATION_REGIONS", ())
    return tmp_path, path, baseline, count


def run(estate, *extra):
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
            *extra,
        ]
    )


def test_exact_reviewed_context_keeps_raw_findings_visible(estate, capsys):
    assert run(estate) == 0
    output = capsys.readouterr().out
    assert f"findings={estate[3]}" in output
    assert f"reviewed_nonexecuting_context={estate[3]}" in output
    assert "REVIEWED_NONEXECUTING_CONTEXT" in output


@pytest.mark.parametrize("mutation", ["same-count", "overclaim", "missing"])
def test_source_changes_or_new_claims_cannot_borrow_review(estate, mutation):
    assert run(estate) == 0
    path = estate[1]
    if mutation == "missing":
        path.unlink()
    else:
        marker = b"// " if path.suffix == ".rs" else b"# "
        added = (
            b"changed source"
            if mutation == "same-count"
            else b"RFC " + b"8785 full implementation conformance"
        )
        path.write_bytes(path.read_bytes() + b"\n" + marker + added + b"\n")
    assert run(estate) == 2


def test_unregistered_live_copy_keeps_claim_findings(estate, capsys):
    assert run(estate) == 0
    copied = estate[0] / ("unregistered" + estate[1].suffix)
    copied.write_bytes(estate[1].read_bytes())
    assert run(estate) == 1
    assert "NEW unregistered" in capsys.readouterr().out


def test_post_scan_mutation_does_not_write_a_baseline(estate, monkeypatch):
    assert run(estate) == 0
    original = lints.run_lints
    baseline = estate[2].read_bytes()

    def mutate(*args, **kwargs):
        result = original(*args, **kwargs)
        estate[1].write_bytes(estate[1].read_bytes() + b"\n")
        return result

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert run(estate, "--write-baseline") == 2
    assert estate[2].read_bytes() == baseline


def test_real_diagnostic_sources_have_exact_reviewed_counts(monkeypatch):
    paths = {path for path, _ in ROWS}
    findings = lints.lint_canonical_json_claim(lints.EVALUATOR_ROOT, paths)
    assert len(findings) == 40
    monkeypatch.setattr(
        lints,
        "REVIEWED_NONEXECUTING_CONTEXTS",
        tuple(item for item in lints.REVIEWED_NONEXECUTING_CONTEXTS if item[0] in paths),
    )
    counts = lints.reviewed_context_counts(
        lints.EVALUATOR_ROOT, ("canonical_json_claim",), {"canonical_json_claim": findings}
    )
    assert sum(counts.get("canonical_json_claim", {}).values()) == 40


@pytest.mark.parametrize(("relative", "raw_count", "line_number"), W01_COMPATIBILITY)
def test_w01_owner_review_refuses_same_count_substitution(tmp_path, monkeypatch, relative, raw_count, line_number):
    decision_path = lints.EVALUATOR_ROOT / "anomalon/omega_engine/operations/documentation/ci_repair/w01_compatibility_contexts.json"
    decision = json.loads(decision_path.read_bytes())
    assert decision["decision"] == "APPROVED_BY_REPOSITORY_OWNER"
    assert decision["raw_count"] == sum(row["count"] for row in decision["sources"]) == 44
    assert {(row["path"], row["count"]) for row in decision["sources"]} == {
        (path, count) for path, count, _ in W01_COMPATIBILITY
    }
    entry = next(row for row in decision["sources"] if row["path"] == relative)
    original = (lints.EVALUATOR_ROOT / relative).read_bytes()
    assert hashlib.sha256(original).hexdigest() == entry["sha256"]
    assert line_number in entry["lines"]
    descriptors = tuple(row for row in lints.REVIEWED_NONEXECUTING_CONTEXTS if row[0] == relative)
    assert len(descriptors) == 1
    assert (descriptors[0][1], descriptors[0][4]) == (entry["sha256"], raw_count)
    dest = tmp_path / relative
    dest.parent.mkdir(parents=True)
    dest.write_bytes(original)
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "REVIEWED_CONTEXT_ROOT", tmp_path)
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", descriptors)
    monkeypatch.setattr(lints, "REVIEWED_QUOTATION_REGIONS", ())
    estate = tmp_path, dest, baseline, raw_count
    assert run(estate) == 0
    # Replace an actual constant or refusal literal with an unsupported conformance claim.
    lines = original.decode("utf-8").splitlines(keepends=True)
    replacement = '"RFC ' + '8785 full implementation conformance"'
    lines[line_number - 1], substitutions = re.subn(r'"[^"]+"', replacement, lines[line_number - 1], count=1)
    assert substitutions == 1
    dest.write_bytes("".join(lines).encode("utf-8"))
    assert len(lints.lint_canonical_json_claim(tmp_path, [relative])) == raw_count
    assert run(estate) == 2
