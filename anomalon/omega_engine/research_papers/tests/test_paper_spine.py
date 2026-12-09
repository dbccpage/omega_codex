"""Adversarial format/identity checks against real Pandoc parsing."""
import json
import shutil
from pathlib import Path
from unittest.mock import patch
from uuid import uuid4

import pytest

from anomalon.omega_engine.research_papers.domain.models.paper_typing import (
    ClaimReview,
    FailureReason,
    ReviewEvidence,
    ReviewStatus,
    TypedClaim,
    review_summary,
)
from anomalon.omega_engine.research_papers.use_cases.paper_spine import implementation


@pytest.fixture
def spine():
    return implementation()


@pytest.fixture
def paper(tmp_path):
    path = tmp_path / "paper.md"
    path.write_text('<div align="center"># Test paper</div>\n'
                    '<div align="center">Author</div>\n'
                    '<div align="center">2026-10-16</div>\n'
                    '<div align="center">Version 1.0.0</div>\n\n'
                    '## Abstract\n\nα and $x-y$; repeated $x-y$.\n\n'
                    '$$a+b=c$$\n\n`$not_math$` and reference [1].\n', encoding="utf-8")
    return tmp_path


def test_spine_repeated_occurrences_and_code_exclusion(spine, paper):
    data = spine.initialize(paper)
    assert len(data["equations"]) == 2
    assert len(data["occurrences"]) == 3
    assert data["occurrences"][0]["equation_id"] == data["occurrences"][1]["equation_id"]
    assert data["occurrences"][0]["ast_path"] != data["occurrences"][1]["ast_path"]
    inventory = spine.inventory(paper)
    raw = (paper / "paper.md").read_bytes()
    assert b"".join(raw[x["start_byte"]:x["end_byte"]] for x in inventory["source_lines"]) == raw
    assert inventory["correctness_percentage"] is None


def test_monograph_spine_names_do_not_repeat_the_document_subtype(spine):
    md, registry = spine.spine_paths(Path("operator_lifts_monograph.md"))
    assert md.name == "operator_lifts_math_spine.md"
    assert registry.name == "operator_lifts_math_spine.json"


@pytest.mark.parametrize("changed", ["$x--y$", "$y-x$", "$x+y$"])
def test_sign_and_order_changes_are_rejected(spine, paper, changed):
    spine.initialize(paper)
    path = paper / "paper.md"
    path.write_text(path.read_text().replace("$x-y$", changed, 1))
    with pytest.raises(ValueError, match="SPINE_DRIFT"):
        spine.check(paper)


def test_removed_duplicate_does_not_pass_as_set_equality(spine):
    source = spine.parse("$x-y$ then $x-y$")
    target = spine.parse(r"\(x-y\)", "latex")
    with pytest.raises(ValueError, match="FORMAT_MATH_DRIFT"):
        spine.compare_math(source, target)


def test_tex_conversion_sign_mutation_is_rejected(spine):
    source = spine.parse("$$a-b=c$$")
    with pytest.raises(ValueError, match="FORMAT_MATH_DRIFT"):
        spine.compare_math(source, spine.parse(r"\[a--b=c\]", "latex"))


def test_equation_identity_survives_explicit_revision(spine, paper):
    before = spine.initialize(paper)
    for name in ("paper.md", "paper_math_spine.md"):
        path = paper / name
        path.write_text(path.read_text().replace("x-y", "x+y"))
    after = spine.synchronize(paper)
    assert before["occurrences"][0]["equation_id"] == after["occurrences"][0]["equation_id"]
    assert before["occurrences"][0]["expression_sha256"] != after["occurrences"][0]["expression_sha256"]


def test_source_edit_does_not_silently_import_new_math(spine, paper):
    spine.initialize(paper)
    path = paper / "paper.md"
    path.write_text(path.read_text() + "\n$new_equation$\n")
    with pytest.raises(ValueError, match="Unregistered equation"):
        spine.synchronize(paper)


def test_external_ingestion_shares_paper_identity_but_not_artifact_identity(spine, tmp_path):
    identity = str(uuid4())
    source = tmp_path / "external.md"
    source.write_text("# External\n\n$x-y$\n")
    tex = tmp_path / "external.tex"
    tex.write_text(r"\section{External}\(x-y\)")
    a, b = spine.ingest(source, identity), spine.ingest(tex, identity)
    assert a["paper_id"] == b["paper_id"]
    assert a["artifact_id"] != b["artifact_id"]
    assert all(e["review_status"] == "unreviewed" for e in a["elements"])


def test_identical_bytes_in_different_formats_remain_distinct_artifacts(spine, tmp_path):
    identity = str(uuid4())
    md = tmp_path / "external.md"
    txt = tmp_path / "external.txt"
    md.write_text("$x-y$")
    txt.write_bytes(md.read_bytes())
    a, b = spine.ingest(md, identity), spine.ingest(txt, identity)
    assert a["artifact_sha256"] == b["artifact_sha256"]
    assert a["artifact_id"] != b["artifact_id"]


def claim(statement="x = x"):
    return TypedClaim(claim_id=uuid4(), statement=statement, kind="theorem", domain="integers")


def evidence():
    return ReviewEvidence(locator="proof.lean:identity", sha256="a"*64,
                          method="lean_kernel", scope="The supplied formal statement only")


def test_85_percent_is_inventory_fraction_and_unreviewed_is_not_wrong():
    claims = tuple(claim() for _ in range(100))
    reviews = tuple(ClaimReview(claim_id=c.claim_id, claim_content_sha256=c.content_sha256,
                               reviewer="test", status=ReviewStatus.SUPPORTED,
                               evidence=(evidence(),), explanation="Scoped proof") for c in claims[:85])
    summary = review_summary(claims, reviews)
    assert summary["supported_fraction"] == "17/20"
    assert summary["counts"]["unreviewed"] == 15
    assert summary["refuted_fraction"] == "0"
    assert summary["probability_paper_is_true"] is None


def test_changed_assumption_invalidates_prior_review():
    old = claim()
    review = ClaimReview(claim_id=old.claim_id, claim_content_sha256=old.content_sha256,
                         reviewer="test", status=ReviewStatus.SUPPORTED,
                         evidence=(evidence(),), explanation="Scoped proof")
    new = old.model_copy(update={"assumptions": ("changed domain assumption",), "critical": True})
    summary = review_summary((new,), (review,))
    assert summary["counts"]["stale"] == 1
    assert summary["critical_blockers"] == [str(new.claim_id)]


def test_copies_cannot_inflate_claim_count():
    c = claim()
    with pytest.raises(ValueError, match="Duplicate claim"):
        review_summary((c, c), ())


def test_refutation_requires_evidence_and_typed_reason():
    c = claim()
    with pytest.raises(ValueError):
        ClaimReview(claim_id=c.claim_id, claim_content_sha256=c.content_sha256,
                    reviewer="test", status=ReviewStatus.REFUTED, explanation="False")
    review = ClaimReview(claim_id=c.claim_id, claim_content_sha256=c.content_sha256,
                         reviewer="test", status=ReviewStatus.REFUTED, evidence=(evidence(),),
                         reasons=(FailureReason.INVALID_INFERENCE,), explanation="Counterexample")
    assert review_summary((c,), (review,))["refuted_fraction"] == "1"


def test_empty_inventory_has_no_percentage():
    assert review_summary((), ())["supported_fraction"] is None


def test_transitive_critical_dependency_and_cycle_block_release():
    a, b, c = claim(), claim(), claim()
    a = a.model_copy(update={"depends_on": (b.claim_id,), "critical": True})
    b = b.model_copy(update={"depends_on": (c.claim_id,)})
    reviews = tuple(ClaimReview(claim_id=x.claim_id, claim_content_sha256=x.content_sha256,
                               reviewer="test", status=ReviewStatus.SUPPORTED,
                               evidence=(evidence(),), explanation="Scoped proof") for x in (a, b))
    assert review_summary((a, b, c), reviews)["critical_blockers"] == [str(a.claim_id)]
    b = b.model_copy(update={"depends_on": (a.claim_id,)})
    reviews = tuple(ClaimReview(claim_id=x.claim_id, claim_content_sha256=x.content_sha256,
                               reviewer="test", status=ReviewStatus.SUPPORTED,
                               evidence=(evidence(),), explanation="Scoped proof") for x in (a, b))
    assert review_summary((a, b), reviews)["critical_blockers"] == [str(a.claim_id)]


@pytest.mark.skipif(not shutil.which("xelatex"), reason="xelatex required for PDF build")
def test_pdf_build_and_post_build_byte_mutation(spine, paper):
    scripts = paper / "scripts"
    scripts.mkdir()
    template = Path(spine.__file__).parent
    shutil.copy(template / "obstruction-preamble.tex", scripts)
    md = paper / "paper.md"
    markdown = md.read_text(encoding="utf-8")
    md.write_text(markdown.replace("α and", "Alpha and"), encoding="utf-8")
    spine.initialize(paper)
    result = spine.build(paper)
    assert result["pdf_symbolic_equivalence"] == "not_established"
    locations = json.loads((paper / "docs/equation_locations.json").read_text())
    assert locations["status"] == "all_occurrences_located"
    assert len(locations["locations"]) == 3
    assert spine.verify_render(paper)["status"] == "PASS"
    pdf = paper / "paper.pdf"
    pdf.write_bytes(pdf.read_bytes() + b"\n% post-build modification\n")
    with pytest.raises(ValueError, match="RENDER_BINDING_DRIFT"):
        spine.verify_render(paper)


def test_spine_is_not_a_second_root_manuscript(spine, paper):
    from anomalon.omega_engine.research_papers.use_cases.paper_edition.rebuild import find_root_manuscript
    spine.initialize(paper)
    found, _ = find_root_manuscript(paper)
    assert found == paper / "paper.md"


def test_external_tex_cannot_read_local_input(spine, tmp_path):
    secret = tmp_path / "private.txt"
    secret.write_text("LOCAL_FILE_MUST_NOT_BE_IMPORTED")
    tex = tmp_path / "external.tex"
    tex.write_text(r"\input{" + str(secret) + "}")
    try:
        result = spine.ingest(tex, str(uuid4()))
    except ValueError:
        return  # Sandboxed reader may refuse unresolved includes.
    assert "LOCAL_FILE_MUST_NOT_BE_IMPORTED" not in json.dumps(result)


def test_implementation_is_the_packaged_module():
    assert implementation().__name__ == "anomalon.omega_engine.research_papers.infrastructure.paper_spine_impl"


def test_absent_implementation_is_a_typed_refusal(capsys):
    from anomalon.omega_engine.research_papers.use_cases import paper_spine as adapter

    dependency = "anomalon.omega_engine.research_papers.infrastructure.paper_spine_impl"
    with patch.object(adapter, "importlib") as loader:
        loader.import_module.side_effect = ModuleNotFoundError(name=dependency)
        assert adapter.main(["build"]) == 2
    loader.import_module.assert_called_once_with(dependency)
    assert capsys.readouterr().out == "SPINE_IMPLEMENTATION_ABSENT\n"


def test_missing_dependency_is_not_misreported_as_missing_implementation(monkeypatch):
    from anomalon.omega_engine.research_papers.use_cases import paper_spine as adapter

    def missing_dependency():
        raise ModuleNotFoundError("missing dependency", name="example_dependency")

    monkeypatch.setattr(adapter, "implementation", missing_dependency)
    with pytest.raises(ModuleNotFoundError) as caught:
        adapter.main(["build"])
    assert caught.value.name == "example_dependency"
