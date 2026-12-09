"""Falsifying unit tests for sprint_gate_verifier."""

from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.cicd.sprint_gate_verifier import (
    SCHEMA_VERSION,
    main,
    verify_sprint,
)


def _write_clean_sprint(root: Path, sprint_id: str = "999", risk_score: str = "0.25") -> Path:
    sprint_dir = root / "anomalon/omega_engine/ppo" / "plans" / "sprints" / sprint_id
    for sub in ("0_planning_documents", "1_issues", "evidence"):
        (sprint_dir / sub).mkdir(parents=True, exist_ok=True)

    (sprint_dir / "0_planning_documents" / "discovery.md").write_text(
        "# Discovery\n\nBaseline: 12 passed in 0.40s.\n",
        encoding="utf-8",
    )
    (sprint_dir / f"sprint_{sprint_id}_plan.md").write_text(
        f"# Sprint {sprint_id} Plan\n\n"
        "**Total Points:** 5\n\n"
        f"### STORY-{sprint_id}-001: Harden gate (5 pts)\n\n"
        "#### Acceptance Criteria\n"
        "- [ ] Valid input emits PASS receipt.\n"
        "- [ ] Invalid input returns typed refusal.\n\n"
        "#### Test Requirements\n"
        "- Test tier: unit\n"
        "- Test file: anomalon/omega_engine/operations/tests/cicd/test_sprint_gate_verifier.py\n"
        "- Negative control: missing evidence triggers NO_PATH_NO_CREDIT\n",
        encoding="utf-8",
    )
    (sprint_dir / "kickoff.md").write_text(
        f"# Sprint {sprint_id} Kickoff\n\nBranch: sprint-{sprint_id}\n",
        encoding="utf-8",
    )
    (sprint_dir / "quality_gates.md").write_text(
        f"# Sprint {sprint_id} Quality Gates\n\n- [x] **python-code**\n",
        encoding="utf-8",
    )
    (sprint_dir / "review.md").write_text(
        f"# Sprint {sprint_id} Review\n\n"
        "**Status:** APPROVED\n\n"
        "- Product Owner: APPROVED\n"
        "- Techne Code Soviet Inspector: PASS\n"
        "- Blackrod: APPROVED\n",
        encoding="utf-8",
    )
    ev_file = sprint_dir / "evidence" / f"STORY-{sprint_id}-001_test.txt"
    ev_file.write_text("12 passed in 0.40s\n", encoding="utf-8")
    (sprint_dir / "completion.md").write_text(
        f"# Sprint {sprint_id} Completion\n\n"
        "## Story Completion\n\n"
        "| Story | Status | Evidence path | Notes |\n"
        "| --- | --- | --- | --- |\n"
        f"| STORY-{sprint_id}-001 | DONE_WITH_RECEIPT | evidence/STORY-{sprint_id}-001_test.txt | verified |\n\n"
        "## Quality Gates\n\n"
        "| Gate | Result |\n"
        "| --- | --- |\n"
        "| pr_fast_gate | PASS |\n",
        encoding="utf-8",
    )
    (sprint_dir / "evidence" / "devops_ci.log").write_text("ci green\n", encoding="utf-8")
    (sprint_dir / "devops_review.md").write_text(
        f"# Sprint {sprint_id} DevOps Review\n\n"
        "SPRINT_DEVOPS_REVIEW: PASS\n\n"
        "| Platform | Status | Receipt / Reason |\n"
        "| --- | --- | --- |\n"
        "| Vercel | N/A -- python-only sprint | N/A -- no web files changed |\n"
        "| Render | N/A -- python-only sprint | N/A -- no rust engine files changed |\n"
        "| Supabase | N/A -- no DB change | N/A -- no migrations |\n"
        "| CircleCI | PASS | evidence/devops_ci.log |\n",
        encoding="utf-8",
    )
    (sprint_dir / "retrospective.md").write_text(
        f"# Sprint {sprint_id} Retrospective\n\n"
        "## Metrics\n\n1/1 story delivered (5/5 pts).\n\n"
        "## Techne Code Soviet Inspector\n\n0 VETOs, 1 mutation killed.\n\n"
        "## Cleanup Disposition\n\nStopping rule: 0 defects found; no N-0 sprint.\n\n"
        "## Meta-Learning\n\nAutoskill Hash: none\n",
        encoding="utf-8",
    )
    (sprint_dir / "vp_briefing.md").write_text(
        f"# Sprint {sprint_id} VP Briefing\n\n"
        f"Risk Score: {risk_score}\n\n"
        "Status: COMPLETED_SADC_VP\n",
        encoding="utf-8",
    )
    return sprint_dir


def _codes(receipt: dict[str, object]) -> set[str]:
    return {f["code"] for f in receipt["findings"]}  # type: ignore[index]


def test_clean_sprint_passes_every_stage_and_writes_receipt(tmp_path: Path) -> None:
    sprint_dir = _write_clean_sprint(tmp_path)
    receipt_path = sprint_dir / "evidence" / "gate_receipt.json"
    for stage in (
        "planning",
        "review",
        "execution",
        "devops",
        "retrospective",
        "vp-briefing",
        "archive",
    ):
        rc = main(
            [
                "--repo-root",
                str(tmp_path),
                "--sprint-dir",
                str(sprint_dir),
                "--stage",
                stage,
                "--receipt-out",
                str(receipt_path),
            ]
        )
        assert rc == 0, f"expected stage {stage} to pass"
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert data["schema"] == SCHEMA_VERSION
    assert data["authority_effect"] == "None"
    assert data["status"] == "PASS"
    assert data["error_count"] == 0
    assert len(data["checked_files"]) >= 7


def test_planning_refuses_missing_discovery_and_tbd_and_over_capacity(tmp_path: Path) -> None:
    sprint_dir = _write_clean_sprint(tmp_path)
    (sprint_dir / "0_planning_documents" / "discovery.md").unlink()
    r1 = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="planning")
    assert r1["status"] == "REFUSED"
    assert "DISCOVERY_WITNESS_MISSING" in _codes(r1)

    (sprint_dir / "0_planning_documents" / "discovery.md").write_text("Baseline: TBD\n", encoding="utf-8")
    (sprint_dir / "sprint_999_plan.md").write_text(
        "# Plan\n**Total Points:** 31\n\n### STORY-999-001: X\n- Test file: TBD\n",
        encoding="utf-8",
    )
    r2 = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="planning")
    codes = _codes(r2)
    assert "UNFILLED_PLACEHOLDER" in codes
    assert "PLAN_CAPACITY_EXCEEDED" in codes
    assert "STORY_MISSING_TEST_FILE" in codes
    assert "STORY_MISSING_TEST_TIER" in codes
    assert "STORY_MISSING_NEGATIVE_CONTROL" in codes


def test_review_execution_devops_and_svp_escalation_refusals(tmp_path: Path) -> None:
    sprint_dir = _write_clean_sprint(tmp_path, risk_score="0.85")
    (sprint_dir / "review.md").write_text("# Review\nStatus: CHANGES_REQUESTED\n", encoding="utf-8")
    r_rev = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="review")
    assert "REVIEW_NOT_APPROVED" in _codes(r_rev)
    assert "REVIEW_MISSING_APPROVERS" in _codes(r_rev)

    sprint_dir2 = _write_clean_sprint(tmp_path, sprint_id="998", risk_score="0.85")
    (sprint_dir2 / "evidence" / "STORY-998-001_test.txt").write_bytes(b"")
    r_exec = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir2, stage="execution")
    assert "NO_PATH_NO_CREDIT" in _codes(r_exec)

    (sprint_dir2 / "evidence" / "STORY-998-001_test.txt").write_text("ok\n", encoding="utf-8")
    (sprint_dir2 / "devops_review.md").write_text(
        "# DevOps\nSPRINT_DEVOPS_REVIEW: PASS\n| Vercel | PASS | ok |\n",
        encoding="utf-8",
    )
    r_dev = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir2, stage="devops")
    assert "DEVOPS_MISSING_PLATFORM_DISPOSITION" in _codes(r_dev)

    sprint_dir3 = _write_clean_sprint(tmp_path, sprint_id="997", risk_score="0.85")
    r_svp = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir3, stage="vp-briefing")
    assert "SVP_ESCALATION_REQUIRED" in _codes(r_svp)

    (sprint_dir3 / "1_issues" / "vp_escalation_to_svp.yaml").write_text("risk: 0.85\n", encoding="utf-8")
    (sprint_dir3 / "1_issues" / "svp_briefing.md").write_text("# SVP Briefing\n", encoding="utf-8")
    r_svp_ok = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir3, stage="vp-briefing")
    assert r_svp_ok["status"] == "PASS"


def test_anti_slop_scanners_catch_bad_code_and_allow_clean_code(tmp_path: Path) -> None:
    bad_py = tmp_path / "tests" / "test_bad.py"
    bad_py.parent.mkdir(parents=True, exist_ok=True)
    bad_py.write_text(
        "import sys\n"
        "from unittest.mock import MagicMock\n"
        "sys.path.insert(0, '.')\n"
        "def helper():\n"
        "    try:\n"
        "        return 1\n"
        "    except Exception:\n"
        "        pass\n"
        "def test_tautology():\n"
        "    m = MagicMock()\n"
        "    m()\n"
        "    m.assert_called_once()\n"
        "    assert True\n"
        "def test_empty():\n"
        "    return\n",
        encoding="utf-8",
    )
    bad_rs = tmp_path / "src" / "lib.rs"
    bad_rs.parent.mkdir(parents=True, exist_ok=True)
    bad_rs.write_text(
        "pub fn f(x: Option<i32>) -> i32 { x.unwrap() }\n"
        "#[cfg(test)]\n"
        "mod tests {\n"
        "    #[test]\n"
        "    #[ignore]\n"
        "    fn t() { assert!(true); }\n"
        "}\n",
        encoding="utf-8",
    )
    bad_ts = tmp_path / "app" / "client.tsx"
    bad_ts.parent.mkdir(parents=True, exist_ok=True)
    bad_ts.write_text(
        "'use client';\n"
        "const k = process.env.SUPABASE_SERVICE_ROLE_KEY as any;\n"
        "test.skip('x', () => {});\n",
        encoding="utf-8",
    )
    bad_sql = tmp_path / "supabase" / "001_init.sql"
    bad_sql.parent.mkdir(parents=True, exist_ok=True)
    bad_sql.write_text("CREATE TABLE public.items (id uuid primary key);\n", encoding="utf-8")

    r_bad = verify_sprint(
        repo_root=tmp_path,
        sprint_dir=None,
        stage="planning",
        scan_files=[bad_py, bad_rs, bad_ts, bad_sql],
    )
    codes = _codes(r_bad)
    assert "PY_SYSPATH_HACK" in codes
    assert "PY_SWALLOWED_EXCEPTION" in codes
    assert "PY_TAUTOLOGY_ASSERT" in codes
    assert "PY_EMPTY_TEST_OR_SILENT_SKIP" in codes
    assert "RS_NAKED_UNWRAP" in codes
    assert "RS_UNJUSTIFIED_IGNORE" in codes
    assert "RS_TAUTOLOGY_ASSERT" in codes
    assert "TS_TYPE_ESCAPE" in codes
    assert "TS_SKIPPED_TEST" in codes
    assert "SEC_SERVER_SECRET_IN_CLIENT" in codes
    assert "SQL_MISSING_RLS" in codes

    clean_rs = tmp_path / "src" / "clean.rs"
    clean_rs.write_text(
        "pub fn g(x: Option<i32>) -> Option<i32> { x }\n"
        "#[cfg(test)]\n"
        "mod tests {\n"
        "    #[test]\n"
        "    fn ok() { assert_eq!(super::g(Some(3)).unwrap(), 3); }\n"
        "}\n",
        encoding="utf-8",
    )
    clean_sql = tmp_path / "supabase" / "002_rls.sql"
    clean_sql.write_text(
        "CREATE TABLE public.notes (id uuid primary key);\n"
        "ALTER TABLE public.notes ENABLE ROW LEVEL SECURITY;\n",
        encoding="utf-8",
    )
    r_clean = verify_sprint(
        repo_root=tmp_path,
        sprint_dir=None,
        stage="planning",
        scan_files=[clean_rs, clean_sql],
    )
    assert r_clean["status"] == "PASS"
    assert r_clean["error_count"] == 0


def test_mock_only_and_unjustified_skip_refused(tmp_path: Path) -> None:
    mock_test = tmp_path / "tests" / "test_mock_only.py"
    mock_test.parent.mkdir(parents=True, exist_ok=True)
    mock_test.write_text(
        "import pytest\n"
        "from unittest.mock import MagicMock\n"
        "def test_only_mock():\n"
        "    m = MagicMock()\n"
        "    m()\n"
        "    m.assert_called_once()\n"
        "def test_skip():\n"
        "    pytest.skip('missing')\n",
        encoding="utf-8",
    )
    r = verify_sprint(repo_root=tmp_path, sprint_dir=None, stage="planning", scan_files=[mock_test])
    codes = _codes(r)
    assert "PY_MOCK_ONLY_TEST" in codes
    assert "PY_UNJUSTIFIED_SKIP" in codes


def test_sprint_template_has_required_files_and_clean_fences() -> None:
    repo_root = Path(__file__).resolve().parents[5]
    tmpl = repo_root / "anomalon/omega_engine/ppo" / "plans" / "sprints" / "000_sprint_template"
    required = (
        "README.md",
        "backlog.md",
        "sprint_NNN_plan.md",
        "kickoff.md",
        "pre_sprint_checklist.md",
        "quality_gates.md",
        "review.md",
        "completion.md",
        "devops_review.md",
        "retrospective.md",
        "vp_briefing.md",
        "sprint_example_plan.md",
        "0_planning_documents/README.md",
        "1_issues/README.md",
        "evidence/README.md",
    )
    for rel in required:
        path = tmpl / rel
        assert path.is_file(), f"missing template file: {rel}"
        text = path.read_text(encoding="utf-8")
        assert "``` ext" not in text, f"corrupted fence in {rel}"
        assert "coda_project_planning" not in text, f"stale path in {rel}"


def test_blackrod_blocking_decision_blocks_devops_and_mitigation_unblocks(tmp_path: Path) -> None:
    sprint_dir = _write_clean_sprint(tmp_path, sprint_id="996")
    report = sprint_dir / "1_issues" / "blackrod_action_report.md"

    report.write_text(
        "# Blackrod Action Report\n\n"
        "## Enforcement Decision\n\n"
        "STRIP_DONE_CREDIT\n\n"
        "## Enforcement Items\n\n"
        "| Priority | Target | Defect / Breach | Required Remediation | Evidence Path |\n"
        "| --- | --- | --- | --- | --- |\n"
        "| P0 | STORY-996-001 | Missing negative control | Add falsifying assertion | `evidence/STORY-996-001_remediation.txt` |\n",
        encoding="utf-8",
    )
    r_block = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="devops")
    assert r_block["status"] == "REFUSED"
    assert "BLACKROD_ENFORCEMENT_BLOCK" in _codes(r_block)

    r_retro = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="retrospective")
    assert r_retro["status"] == "REFUSED"
    assert "BLACKROD_ENFORCEMENT_BLOCK" in _codes(r_retro)

    report.write_text(
        "# Blackrod Action Report\n\n"
        "## Enforcement Decision\n\n"
        "NO_ACTION\n\n"
        "## Resolution Evidence\n\n"
        "- `evidence/does_not_exist.txt`\n",
        encoding="utf-8",
    )
    r_fake_clear = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="devops")
    assert r_fake_clear["status"] == "REFUSED"
    assert "BLACKROD_MITIGATION_MISSING_EVIDENCE" in _codes(r_fake_clear)

    remediation = sprint_dir / "evidence" / "STORY-996-001_remediation.txt"
    remediation.write_text("mutation witness killed\n", encoding="utf-8")
    report.write_text(
        "# Blackrod Action Report\n\n"
        "## Enforcement Decision\n\n"
        "NO_ACTION\n\n"
        "## Resolution Evidence\n\n"
        "- `evidence/STORY-996-001_remediation.txt`\n\n"
        "## Prior Enforcement History\n\n"
        "- `STRIP_DONE_CREDIT` resolved after remediation test passed.\n",
        encoding="utf-8",
    )
    r_unblocked = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="devops")
    assert r_unblocked["status"] == "PASS"
    assert r_unblocked["error_count"] == 0

    report.write_text(
        "# Blackrod Action Report\n\n"
        "## Enforcement Decision\n\n"
        "ARCHITECT_OVERRIDE\n\n"
        "## Architect Override Rationale\n\n"
        "Too short\n",
        encoding="utf-8",
    )
    r_bad_override = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="devops")
    assert "BLACKROD_OVERRIDE_MISSING_RATIONALE" in _codes(r_bad_override)

    report.write_text(
        "# Blackrod Action Report\n\n"
        "## Enforcement Decision\n\n"
        "ARCHITECT_OVERRIDE\n\n"
        "## Architect Override Rationale\n\n"
        "Accepted risk under Sprint 996 because legacy shim is scheduled for removal.\n",
        encoding="utf-8",
    )
    r_ok_override = verify_sprint(repo_root=tmp_path, sprint_dir=sprint_dir, stage="devops")
    assert r_ok_override["status"] == "PASS"
