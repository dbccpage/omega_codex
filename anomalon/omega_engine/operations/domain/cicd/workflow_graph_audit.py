"""Give the workflow graph validator a caller, across all four hosts.

`EPIC-OE-OEWAS-004` states two invariants:

* **Acyclic Execution Law** -- every execution plan is a DAG, `Gamma_2 = 0`.
* **Clean Port Invariant** -- every step consumes declared input types and emits
  certified output envelopes.

`workflow_graph.validate_workflow` checks both. It detects cycles, matches port
colours, and reports operations that are not skills in the garden. It is
complete and correct.

**Nothing imported it.** That is the fourth consecutive sprint to find correct
code with no caller (028 aimed at a fixture, 035 no caller, 036 a declaration
that never consulted its evaluator, and now this).

Run for the first time, it reports that **every workflow in the repository is
invalid** -- all three, in all four hosts:

===============================  ==========================================
`contract_compliance_audit`      colour mismatch; `meta-law-contract-enforcer`
                                 is not a skill
`cppms_commit_sync`              `techne-github` substituted into slot 0 twice
                                 -- a cycle, in canon only
`paper_proof_release`            colour mismatch; `paper-build` is not a skill
===============================  ==========================================

Both stated invariants are violated by the shipped data.

## The canonical copy is the worse one

Sprint 036 found `cppms_commit_sync_workflow.json` drifting between canon and the
three mirrors, and left the question of which was authoritative open because
nothing indicated an answer.

This audit answers it, and not in the expected direction: **canon carries the
cycle and the mirrors do not.** Syncing `.agents` over the mirrors -- the obvious
repair -- would have propagated a cycle obstruction to three more hosts.

Neither copy is clean; they are broken differently. That is why this module
reports and does not repair.

AuthorityEffect: None. Validating a workflow is not authorising its execution.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OEWAS-004)
Claim: urn:omega:operations:cicd:workflow_graph_audit:v1
Scope fence: Pure workflow DAG and port-invariant audit over injected validator port; creates no execution authority.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

#: The hosts that carry a `workflows/` directory.
WORKFLOW_HOSTS: tuple[str, ...] = (".agents", ".claude", ".codex")


class WorkflowAuditError(ValueError):
    """The audit cannot produce a verdict from what it was given."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"WORKFLOW_AUDIT_ERROR[{code}]: {detail}")
        self.code = code
        self.detail = detail


@dataclass(frozen=True, slots=True)
class HostWorkflowFinding:
    """One host's workflows, validated."""

    host: str
    workflows: int
    invalid: int
    codes: tuple[str, ...]
    unknown_operations: tuple[str, ...]

    @property
    def is_clean(self) -> bool:
        return self.invalid == 0

    def render(self) -> str:
        if self.is_clean:
            return f"OK        {self.host}/workflows  {self.workflows} valid"
        return (
            f"INVALID   {self.host}/workflows  {self.invalid} of {self.workflows} "
            f"codes={list(self.codes)}"
        )


class WorkflowHostFailure(Exception):
    """The registered validator refused a host. The message is the validator's."""


_WORKFLOW_VALIDATOR: Callable[[Path], tuple[Any, tuple[str, ...]]] | None = None


def register_workflow_validator(
    validator: Callable[[Path], tuple[Any, tuple[str, ...]]],
) -> None:
    """Register the host workflow validator used by ``audit_host``."""
    global _WORKFLOW_VALIDATOR
    _WORKFLOW_VALIDATOR = validator


def _validate_host(directory: Path) -> tuple[Any, tuple[str, ...]]:
    if _WORKFLOW_VALIDATOR is None:
        raise RuntimeError(
            "No workflow validator registered in domain port registry."
        )
    return _WORKFLOW_VALIDATOR(directory)


def audit_host(repo_root: Path, host: str) -> HostWorkflowFinding:
    """Validate one host's workflow directory."""
    directory = repo_root / host / "workflows"
    try:
        reports, unknown = _validate_host(directory)
    except WorkflowHostFailure as error:
        raise WorkflowAuditError("HOST_UNREADABLE", f"{host}: {error}") from error
    invalid = [report for report in reports if not report.is_valid]
    codes = sorted({finding.code for report in reports for finding in report.findings})
    return HostWorkflowFinding(
        host=host,
        workflows=len(reports),
        invalid=len(invalid),
        codes=tuple(codes),
        unknown_operations=tuple(unknown),
    )


def audit_all_hosts(repo_root: Path) -> list[HostWorkflowFinding]:
    """Validate every host that carries workflows.

    Refuses to report nothing. A sweep that found no host to check has produced
    no evidence, and reporting it as clean is the vacuous pass this estate has
    met in eight consecutive sprints.
    """
    findings: list[HostWorkflowFinding] = []
    for host in WORKFLOW_HOSTS:
        if not (repo_root / host / "workflows").is_dir():
            continue
        findings.append(audit_host(repo_root, host))
    if not findings:
        raise WorkflowAuditError(
            "NO_HOSTS", "no host carries a workflows directory; nothing was examined"
        )
    return findings


def canonical_only_codes(findings: list[HostWorkflowFinding]) -> tuple[str, ...]:
    """Finding codes present in canon and in no mirror.

    Sprint 036 left open which copy of the drifted workflows was authoritative.
    A code appearing only in `.agents` means the canonical copy carries a defect
    the mirrors do not -- so syncing canon outward would spread it.
    """
    canonical = next((f for f in findings if f.host == ".agents"), None)
    if canonical is None:
        return ()
    mirrored: set[str] = set()
    for finding in findings:
        if finding.host != ".agents":
            mirrored.update(finding.codes)
    return tuple(sorted(set(canonical.codes) - mirrored))


def format_report(findings: list[HostWorkflowFinding]) -> str:
    """Render the sweep, leading with what is invalid."""
    if not findings:
        raise WorkflowAuditError("NO_HOSTS", "no findings to report")
    lines = ["Workflow graph audit (Acyclic Execution Law, Clean Port Invariant)", ""]
    lines.extend(f"  {finding.render()}" for finding in findings)
    clean = sum(1 for finding in findings if finding.is_clean)
    lines.append("")
    lines.append(f"  {clean} of {len(findings)} hosts clean")

    unknown: set[str] = set()
    for finding in findings:
        unknown.update(finding.unknown_operations)
    if unknown:
        lines.append(
            "  operations named by a workflow that are not skills: "
            + ", ".join(sorted(unknown))
        )

    only_canon = canonical_only_codes(findings)
    if only_canon:
        lines.append("")
        lines.append(
            "  present in .agents and in no mirror: "
            + ", ".join(only_canon)
            + " -- syncing canon outward would spread it"
        )
    lines.append("AuthorityEffect: None")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """Exit 0 when every host's workflows validate, 1 otherwise, 2 on refusal."""
    import argparse

    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(description="Audit workflow graphs.")
    parser.add_argument("--repo-root", default=".")
    args = parser.parse_args(argv)
    repo_root = Path(args.repo_root).resolve()

    # The validator lives in a sibling package with no packaging metadata, so a
    # script invocation has to put the repository root on the path itself. Tests
    # get this from pytest's rootdir; a CLI does not.
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))

    try:
        findings = audit_all_hosts(repo_root)
    except WorkflowAuditError as error:
        print(str(error))
        return 2
    print(format_report(findings))
    return 1 if any(not finding.is_clean for finding in findings) else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
