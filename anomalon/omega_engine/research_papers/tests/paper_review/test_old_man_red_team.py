"""Targeted tests for OldManRedTeam use case in paper review."""

import json
import pathlib

from anomalon.omega_engine.research_papers.use_cases.paper_review.old_man_red_team import (
    OldManAuditResult,
    OldManRedTeam,
)


def test_old_man_red_team_audit_authority_gap(tmp_path: pathlib.Path):
    repo_root = pathlib.Path(__file__).resolve().parents[3]
    paper_dir = repo_root / "omega_engine_atlas" / "005_the_authority_gap"
    assert paper_dir.is_dir(), f"paper package is missing: {paper_dir}"

    out_dir = tmp_path / "omc_dags"
    elder = OldManRedTeam(repo_root=repo_root, output_dir=out_dir)
    res = elder.audit_paper(paper_dir)

    assert isinstance(res, OldManAuditResult)
    assert res.verdict in ("GO", "GO_WITH_OBLIGATIONS")
    assert res.audit_id == "omc_report_005_the_authority_gap"
    assert res.authority_effect == "None"
    assert res.natural_science_gates["limit_honesty"] == "PASS"
    assert res.natural_science_gates["synthetic_curves_free"] == "PASS"

    # Verify emitted files: JSONL only, no Markdown report
    jsonl_p = pathlib.Path(res.jsonl_path)
    assert jsonl_p.is_file()
    assert not (out_dir / f"{res.audit_id}.md").exists()
    assert res.markdown_path == ""

    # Verify JSONL content
    line = json.loads(jsonl_p.read_text(encoding="utf-8").strip())
    assert line["audit_id"] == "omc_report_005_the_authority_gap"
    assert line["verdict"] == res.verdict
    assert line["authority_effect"] == "None"


def test_old_man_red_team_synthetic_curve_detection(tmp_path: pathlib.Path):
    # Construct a mock paper package with a synthetic curve hack
    mock_paper = tmp_path / "mock_fake_curve"
    mock_paper.mkdir()
    mono = mock_paper / "mock_fake_curve_monograph.md"
    mono.write_text("# Mock Paper\n\n## Abstract\nToy simulation.\n", encoding="utf-8")
    code_dir = mock_paper / "code"
    code_dir.mkdir()
    fake_fig = code_dir / "generate_figures.py"
    fake_fig.write_text("def fake(): return max(val, 0.1)\n", encoding="utf-8")

    out_dir = tmp_path / "omc_dags"
    elder = OldManRedTeam(repo_root=tmp_path, output_dir=out_dir)
    res = elder.audit_paper(mock_paper)

    assert res.verdict == "NO_GO"
    assert res.natural_science_gates["synthetic_curves_free"] == "FAIL"
    assert any("max(..., 0.1)" in b for b in res.decisive_blockers)


def _mock_paper(root: pathlib.Path, prose: str, code: str | None) -> pathlib.Path:
    paper = root / "mock_exactness"
    paper.mkdir()
    (paper / "mock_exactness_monograph.md").write_text("# Mock\n\n## Abstract\n" + prose + "\n", encoding="utf-8")
    if code is not None:
        (paper / "code").mkdir()
        (paper / "code" / "solver.py").write_text(code, encoding="utf-8")
    return paper


def test_quoted_exactness_term_is_a_mention_not_a_claim(tmp_path: pathlib.Path):
    paper = _mock_paper(tmp_path, "| “exact repair” | Changed claims satisfy the declared relation |", None)
    res = OldManRedTeam(repo_root=tmp_path, output_dir=tmp_path / "omc").audit_paper(paper)
    assert res.dual_witness_status == "N_A"


def test_unquoted_exactness_claim_without_dual_code_is_primal_only(tmp_path: pathlib.Path):
    paper = _mock_paper(tmp_path, "The host reaches an exact repair on every instance.", None)
    res = OldManRedTeam(repo_root=tmp_path, output_dir=tmp_path / "omc").audit_paper(paper)
    assert res.dual_witness_status == "PRIMAL_ONLY"
    assert res.verdict == "NO_GO"


def test_residual_is_not_mistaken_for_a_dual_certificate(tmp_path: pathlib.Path):
    code = "def residual_witness(x):\n    return x\n"
    paper = _mock_paper(tmp_path, "The host reaches an exact repair on every instance.", code)
    res = OldManRedTeam(repo_root=tmp_path, output_dir=tmp_path / "omc").audit_paper(paper)
    assert res.dual_witness_status == "PRIMAL_ONLY"


def test_dual_certificate_identifier_is_recognised(tmp_path: pathlib.Path):
    code = "def check_dual_circulation_certificate(y):\n    return y\n"
    paper = _mock_paper(tmp_path, "The host reaches an exact repair on every instance.", code)
    res = OldManRedTeam(repo_root=tmp_path, output_dir=tmp_path / "omc").audit_paper(paper)
    assert res.dual_witness_status == "EXACT_VERIFIED"
