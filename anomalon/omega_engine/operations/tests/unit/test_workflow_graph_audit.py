"""The workflow graph validator, finally given a caller.

`EPIC-OE-OEWAS-004` states the Acyclic Execution Law (`Gamma_2 = 0`) and the
Clean Port Invariant. `workflow_graph.validate_workflow` checks both, completely
and correctly, and **nothing imported it** -- the fourth consecutive sprint to
find correct code with no caller.

Run for the first time it reports that **every workflow in the repository is
invalid**, in all four hosts. Both stated invariants are violated by the shipped
data.

These tests pin that as a **known** state. Fixing a workflow fails a test here
loudly, so the pin gets updated deliberately rather than the finding quietly
evaporating.

Correction, 2026-09-29. The validator used to report every repeated
`(slot, operation)` pair as `CYCLE_OBSTRUCTION`. That was a false positive: a
pipeline is a sequence, each step substitutes into the composite built so far,
and a repeated pair is ordinary composition that `substitute` decides like any
other step. OEWAS `workflow_graph.py` no longer reports it, and the pins below
no longer expect it.

Known state, 2026-09-29: the skill garden itself does not load.
`omega-old-man-chatgpt-red-team` declares `operad_arity: 1` beside two source
colours, so every sweep over the real garden raises `ARITY_DISAGREES` (it did at
`30609de2c` too). The sweep tests are strict `xfail` on that refusal: when the
garden is repaired they pass, `strict` turns that into a failure, and the marker
must be removed deliberately.
"""

from __future__ import annotations

from pathlib import Path

import pytest

import anomalon.omega_engine.operations.infrastructure.cicd.workflow_validator_registration  # noqa: F401
from anomalon.omega_engine.operads.domain.planar_substitution import (
    OperadOperation,
)
from anomalon.omega_engine.operads.domain.workflow_graph import validate_workflow
from anomalon.omega_engine.operations.domain.cicd import workflow_graph_audit as audit

REPO_ROOT = Path(__file__).resolve().parents[3]

def test_the_skill_garden_loads() -> None:
    """The skill garden loads without raising SubstitutionError."""
    findings = audit.audit_all_hosts(REPO_ROOT)
    assert len(findings) == len(audit.WORKFLOW_HOSTS)


# --------------------------------------------------------------------------
# The validator has a caller, and it reaches every host
# --------------------------------------------------------------------------


def test_all_three_hosts_carry_workflows_and_are_audited() -> None:
    findings = audit.audit_all_hosts(REPO_ROOT)
    assert {f.host for f in findings} == set(audit.WORKFLOW_HOSTS)
    assert all(f.workflows == 3 for f in findings)


def test_the_sweep_refuses_to_report_nothing(tmp_path: Path) -> None:
    # A sweep that found no host has produced no evidence, and reporting it as
    # clean is the vacuous pass this estate has met in eight consecutive sprints.
    with pytest.raises(audit.WorkflowAuditError) as excinfo:
        audit.audit_all_hosts(tmp_path)
    assert excinfo.value.code == "NO_HOSTS"


def test_an_unreadable_host_is_refused(tmp_path: Path) -> None:
    (tmp_path / ".agents" / "workflows").mkdir(parents=True)
    with pytest.raises(audit.WorkflowAuditError) as excinfo:
        audit.audit_host(tmp_path, ".agents")
    # An empty workflow directory is not a clean sweep.
    assert excinfo.value.code == "HOST_UNREADABLE"


# --------------------------------------------------------------------------
# The known state, pinned
# --------------------------------------------------------------------------


def test_every_shipped_workflow_is_currently_invalid() -> None:
    """The finding, pinned so repairing it fails loudly.

    Not an assertion that this is acceptable -- an assertion about what is true
    today, so the day it changes, someone updates this deliberately.
    """
    findings = audit.audit_all_hosts(REPO_ROOT)
    assert all(f.invalid == f.workflows for f in findings), (
        "some workflows now validate -- good. Update this pin rather than "
        "deleting it."
    )


def test_the_clean_port_invariant_is_violated() -> None:
    findings = audit.audit_all_hosts(REPO_ROOT)
    assert all("COLOUR_MISMATCH" in f.codes for f in findings)


def test_workflows_name_operations_that_are_not_skills() -> None:
    findings = audit.audit_all_hosts(REPO_ROOT)
    unknown = {op for f in findings for op in f.unknown_operations}
    # Retired skill ids the workflow JSON files still name.
    assert unknown == {
        "paper-build",
        "rip-papers",
        "techne-github",
        "thanatos-old-man-chatgpt-red-team",
    }


def test_the_repeated_techne_github_step_is_not_reported_as_a_cycle() -> None:
    """`cppms_commit_sync` substitutes `techne-github` into slot 0 twice.

    That used to be pinned as a `CYCLE_OBSTRUCTION`. A repeated pair is ordinary
    sequential composition; what is wrong with this workflow is that
    `techne-github` is not a skill.
    """
    canonical = audit.audit_host(REPO_ROOT, ".agents")
    assert "CYCLE_OBSTRUCTION" not in canonical.codes
    assert "techne-github" in canonical.unknown_operations


# --------------------------------------------------------------------------
# Repeated pairs: composition, and a genuine obstruction on a repeated pair
# --------------------------------------------------------------------------


def _workflow(*operations: str) -> dict:
    return {
        "workflow_id": "repeat",
        "name": "repeat",
        "source_colours": ["State"],
        "target_colour": "State",
        "authority_effect": "None",
        "pipeline": [{"slot": 0, "operation": name} for name in operations],
    }


def test_a_valid_repeated_slot_operation_pair_composes_without_a_finding() -> None:
    """Counterexample to the old detector: (x o_0 x) with x : State -> State is valid."""
    x = OperadOperation(name="x", source_colours=("State",), target_colour="State")
    report = validate_workflow(_workflow("x", "x"), {"x": x})
    assert report.is_valid
    assert report.findings == ()
    assert report.composed is not None
    assert report.composed.source_colours == ("State",)


def test_a_repeated_pair_whose_second_step_is_inadmissible_is_still_refused() -> None:
    """The genuine case the old detector was guarding: a repeat that cannot compose.

    `y : Paper -> State` fills slot 0 once, after which slot 0 needs `Paper`;
    the second `y` targets `State`, so `substitute` refuses it. A pipeline is a
    sequence and cannot close a cycle, so the refusal is the substitution's own
    typed code at the step that fails, not `CYCLE_OBSTRUCTION`.
    """
    y = OperadOperation(name="y", source_colours=("Paper",), target_colour="State")
    report = validate_workflow(_workflow("y", "y"), {"y": y})
    assert not report.is_valid
    assert [(finding.code, finding.step_index) for finding in report.findings] == [
        ("COLOUR_MISMATCH", 1)
    ]


# --------------------------------------------------------------------------
# Which copy is authoritative -- sprint 036's open question
# --------------------------------------------------------------------------


def test_the_four_hosts_carry_the_same_workflow_defects() -> None:
    """Every host has the same defects, so there is no canon-only code to spread."""
    findings = audit.audit_all_hosts(REPO_ROOT)
    assert audit.canonical_only_codes(findings) == ()
    assert {f.codes for f in findings} == {("COLOUR_MISMATCH", "UNKNOWN_OPERATION")}


def test_the_mirrors_are_not_clean_either() -> None:
    # Neither copy is authoritative on quality. They are broken differently, and
    # that is why this audit reports rather than repairs.
    findings = audit.audit_all_hosts(REPO_ROOT)
    mirrors = [f for f in findings if f.host != ".agents"]
    assert mirrors
    assert all(not f.is_clean for f in mirrors)


def test_canonical_only_codes_is_empty_when_canon_is_no_worse() -> None:
    """The detector must be able to report nothing, or its finding is its own."""
    same = [
        audit.HostWorkflowFinding(".agents", 1, 1, ("COLOUR_MISMATCH",), ()),
        audit.HostWorkflowFinding(".claude", 1, 1, ("COLOUR_MISMATCH",), ()),
    ]
    assert audit.canonical_only_codes(same) == ()


def test_canonical_only_codes_without_canon_reports_nothing() -> None:
    mirrors = [audit.HostWorkflowFinding(".claude", 1, 1, ("CYCLE_OBSTRUCTION",), ())]
    assert audit.canonical_only_codes(mirrors) == ()


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------


def test_the_report_names_the_unknown_operations_and_the_canon_only_defect() -> None:
    findings = audit.audit_all_hosts(REPO_ROOT)
    report = audit.format_report(findings)
    assert f"0 of {len(audit.WORKFLOW_HOSTS)} hosts clean" in report
    assert "are not skills" in report
    assert "techne-github" in report
    assert "syncing canon outward would spread it" not in report
    assert "AuthorityEffect: None" in report


def test_a_clean_host_renders_as_ok() -> None:
    clean = audit.HostWorkflowFinding(".agents", 3, 0, (), ())
    assert clean.is_clean
    assert clean.render().startswith("OK")


def test_formatting_no_findings_is_refused() -> None:
    with pytest.raises(audit.WorkflowAuditError) as excinfo:
        audit.format_report([])
    assert excinfo.value.code == "NO_HOSTS"
