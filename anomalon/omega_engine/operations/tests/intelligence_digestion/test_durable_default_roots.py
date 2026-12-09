"""Default evidence destinations must survive deletion of a linked worktree."""

from __future__ import annotations

import ast
import json
from pathlib import Path

import pytest

from omega_engine_governance.domain.intelligence_community import canonical_intelligence_route
from anomalon.omega_engine.os.adapters.intelligence_custody.intelligence_root import (
    IntelligenceRootUnresolvedError,
    resolve_intelligence_repo_root,
)
from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints
from omega_engine_woland.use_cases.intelligence_digestion.corpora_scraper import CorporaScraper
from omega_engine_woland.use_cases.intelligence_digestion.paper_review_miner import PaperReviewMiner

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "pyproject.toml").is_file())
HCT_NAMES = ("hct_dendroidal_set", "hct_operadic_nerve", "hct_swarm_phase2", "hct_swarm_phase3")


@pytest.mark.parametrize("factory", [CorporaScraper, PaperReviewMiner])
def test_miner_default_uses_durable_override_but_preserves_explicit_root(
    tmp_path, monkeypatch, factory
):
    durable = tmp_path / "durable"
    durable.mkdir()
    explicit = tmp_path / "explicit"
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(durable))
    assert factory().repo_root == durable
    assert factory(explicit).repo_root == explicit
    assert not list(durable.iterdir()), (
        "constructing a miner must not start archival or write evidence"
    )


@pytest.mark.parametrize("factory", [CorporaScraper, PaperReviewMiner])
def test_miner_refuses_an_unresolved_default(tmp_path, monkeypatch, factory):
    monkeypatch.delenv("OMEGA_INTELLIGENCE_ROOT", raising=False)
    monkeypatch.chdir(tmp_path)
    with pytest.raises(IntelligenceRootUnresolvedError):
        factory()
    assert not list(tmp_path.iterdir())


@pytest.mark.parametrize("name", HCT_NAMES)
def test_hct_main_destination_expression_uses_durable_resolver(name, tmp_path, monkeypatch):
    """Evaluate only the real destination expression, never launch the native research campaign."""
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(tmp_path))
    relative = f"omega_engine_woland/use_cases/{name}_run.py"
    tree = ast.parse((ROOT / relative).read_text(encoding="utf-8"))
    assignment = next(
        node
        for node in ast.walk(tree)
        if isinstance(node, ast.Assign)
        and any(
            isinstance(target, ast.Name) and target.id == "woland_root" for target in node.targets
        )
    )
    expression = compile(ast.Expression(assignment.value), relative, "eval")
    actual = eval(
        expression,
        {
            "resolve_intelligence_repo_root": resolve_intelligence_repo_root,
            "canonical_intelligence_route": canonical_intelligence_route,
        },
    )
    assert actual == tmp_path / "intelligence_community/woland"
    assert not lints.lint_run_roots(ROOT, [relative])


@pytest.mark.parametrize(
    "kind,relative,body,expected_source",
    [
        (
            "swarm",
            "a_swarm_receipt.json",
            '{"paper_id":"a","overall_status":"PASS","stages":[]}',
            "a_swarm_receipt.json",
        ),
        ("markdown", "a_review.md", "# Review\nPASSED\n", "a_review.md"),
        (
            "paper",
            "run/paper/run_all_receipt.json",
            '{"overall_status":"PASS","stages":[]}',
            "run/paper",
        ),
        (
            "certificate",
            "run/independent_certificate_receipt.json",
            '{"status":"PASS","checks":{}}',
            "run",
        ),
        ("omc", "run/omc_report.jsonl", '{"name":"check","status":"PASS"}\n', "run"),
    ],
)
def test_external_review_provenance_is_separate_from_durable_output(
    tmp_path, monkeypatch, kind, relative, body, expected_source
):
    durable = tmp_path / "durable"
    source = tmp_path / "linked-worktree-reviews"
    review = source / relative
    review.parent.mkdir(parents=True)
    review.write_text(body, encoding="utf-8")
    original = review.read_bytes()
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(durable))
    miner = PaperReviewMiner()
    result = miner.run_pipeline(source_dir=source, farm=False)
    assert result["total_records"] == result["lines_written"] == 1, kind
    assert result["source_root"] == str(source.resolve())
    digest = durable / result["output_jsonl"]
    assert json.loads(digest.read_text(encoding="utf-8"))["review_source"] == expected_source
    assert review.read_bytes() == original
    assert list(source.rglob("paper_reviews_digest.jsonl")) == []
    # No retained source-root state may leak into another invocation.
    internal = durable / "internal"
    internal.mkdir()
    (internal / "a_review.md").write_text("PASSED\n", encoding="utf-8")
    explicit_output = tmp_path / "exported.jsonl"
    replay = miner.run_pipeline(source_dir=internal, output_jsonl=explicit_output, farm=False)
    assert replay["source_root"] == str(durable.resolve())
    assert replay["output_jsonl"] == str(explicit_output)
    assert (
        json.loads(explicit_output.read_text(encoding="utf-8"))["review_source"]
        == "internal/a_review.md"
    )


@pytest.mark.parametrize(
    "filename,body,expected_source",
    [
        (
            "a_swarm_receipt.json",
            '{"paper_id":"a","overall_status":"PASS","stages":[]}',
            "a_swarm_receipt.json",
        ),
        ("a_review.md", "PASSED\n", "a_review.md"),
        ("run_all_receipt.json", '{"overall_status":"PASS","summary":{}}', "."),
    ],
)
def test_single_receipt_external_provenance(tmp_path, monkeypatch, filename, body, expected_source):
    durable = tmp_path / "durable"
    source = tmp_path / "external"
    source.mkdir()
    receipt = source / filename
    receipt.write_text(body, encoding="utf-8")
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(durable))
    result = PaperReviewMiner().ingest_single_receipt(receipt, farm=False)
    assert result["status"] == "PASS"
    assert result["source_root"] == str(source)
    digest = durable / result["output_jsonl"]
    assert json.loads(digest.read_text(encoding="utf-8"))["review_source"] == expected_source
    assert receipt.read_text(encoding="utf-8") == body


@pytest.mark.parametrize("entrypoint", ["pipeline", "single_receipt"])
def test_relative_export_reports_resolved_destination(tmp_path, monkeypatch, entrypoint):
    durable = tmp_path / "durable"
    source = tmp_path / "source"
    source.mkdir()
    receipt = source / "a_review.md"
    receipt.write_text("PASSED\n", encoding="utf-8")
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(durable))
    monkeypatch.chdir(tmp_path)
    miner = PaperReviewMiner()
    if entrypoint == "pipeline":
        result = miner.run_pipeline(
            source_dir=source, output_jsonl=Path("exported.jsonl"), farm=False
        )
    else:
        result = miner.ingest_single_receipt(
            receipt, output_jsonl=Path("exported.jsonl"), farm=False
        )
    assert result["output_jsonl"] == str(tmp_path / "exported.jsonl")
    assert (tmp_path / "exported.jsonl").is_file()
