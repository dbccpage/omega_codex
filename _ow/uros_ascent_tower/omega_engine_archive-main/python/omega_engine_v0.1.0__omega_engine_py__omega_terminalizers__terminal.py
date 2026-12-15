"""Terminal-status normalization (spine §3.1-3.3).

A surjective terminalizer mapping validator sub-statuses onto the spine terminal
set ``{Certificate, Refusal, Repair, OracleNeeded}`` via the §3.3 first-match
policy table, plus the §3.2 contradiction-repair step.

FIREWALL: a ``Certificate`` terminal is an EVIDENCE certificate, not Omega
authority. Nothing here touches ``AuthorityBlock``; ``is_auth`` stays False.
This module is an additive projection over the existing public labels.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Dict, List, Optional


class Terminal(str, Enum):
    """Spine terminal set (§3, L2249)."""

    CERTIFICATE = "Certificate"
    REFUSAL = "Refusal"
    REPAIR = "Repair"
    ORACLE_NEEDED = "OracleNeeded"


@dataclass(frozen=True)
class TerminalOutcome:
    """A normalized terminal plus its finite error/repair payload."""

    terminal: Terminal
    detail: str = ""


@dataclass
class ValidatorReport:
    """Finite tagged report consumed by the first-match table (§3.3).

    Each flag is produced only by its corresponding validator predicate. The
    table reads them in priority order; ``oracle_route`` gates rows 2 and 8.
    """

    parse_error: bool = False
    schema_invalid: bool = False
    unsupported_semantics: bool = False
    evidence_ceiling_exceeded: bool = False
    forbidden_mutation: bool = False
    tie_policy_missing: bool = False
    terminal_mismatch: bool = False
    suboptimal: bool = False
    missing_witness: bool = False
    repairable_boundary_violation: bool = False
    local_invalid_no_repair: bool = False
    local_green: bool = False
    global_green: bool = False
    terminal_claim_ok: bool = False
    oracle_route: bool = False
    extra: Dict[str, Any] = field(default_factory=dict)


# Spine §3.1 surjection: SubStatus -> Terminal (finite lookup table). The
# `BoundaryMutation` row is license-policy dependent; here the default license
# treats an unlicensed mutation as a Refusal (mirrors the §3.3 row-4 default).
SUBSTATUS_TO_TERMINAL: Dict[str, Terminal] = {
    "ValidCertificate": Terminal.CERTIFICATE,
    "MalformedPacket": Terminal.REFUSAL,
    "UnsupportedSemantics": Terminal.ORACLE_NEEDED,
    "Suboptimal": Terminal.REPAIR,
    "TerminalMismatch": Terminal.REPAIR,
    "TiePolicyMissing": Terminal.REPAIR,
    "BoundaryMutation": Terminal.REFUSAL,
}


def terminalize_substatus(sub_status: str) -> TerminalOutcome:
    """§3.1 surjection ``τ`` on a single sub-status (total over the table)."""
    term = SUBSTATUS_TO_TERMINAL.get(sub_status)
    if term is None:
        return TerminalOutcome(
            Terminal.ORACLE_NEEDED, f"unknown sub-status {sub_status!r}"
        )
    return TerminalOutcome(term, sub_status)


def repair_on_contradiction(
    consistent: bool, sub_statuses: List[str]
) -> Optional[TerminalOutcome]:
    """§3.2 Terminal Contradiction Repair Lemma.

    If the checked packet state is inconsistent with its declared terminal
    (``consistent`` is False), emit ``Repair(TerminalStatusMismatch)`` with the
    conflicting sub-statuses as the finite payload. Returns ``None`` when there
    is no contradiction.
    """
    if consistent:
        return None
    return TerminalOutcome(
        Terminal.REPAIR, f"TerminalStatusMismatch: {sorted(set(sub_statuses))}"
    )


def normalize_terminal(report: ValidatorReport) -> TerminalOutcome:
    """§3.3 concrete first-match terminalizer table (total, deterministic).

    | Pri | predicate                                              | Terminal     |
    |----:|--------------------------------------------------------|--------------|
    | 1   | ParseError or SchemaInvalid                            | Refusal      |
    | 2   | UnsupportedSemantics with allowed oracle route         | OracleNeeded |
    | 3   | EvidenceCeilingExceeded                                 | Repair       |
    | 4   | ForbiddenMutation                                      | Refusal      |
    | 5   | TiePolicyMissing/TerminalMismatch/Suboptimal/...repair | Repair       |
    | 6   | LocalInvalid with no repair witness class              | Refusal      |
    | 7   | LocalGreen ∧ GlobalGreen ∧ TerminalClaimOK             | Certificate  |
    | 8   | otherwise: OracleNeeded if oracle route else Refusal   | Refusal/Or.. |
    """
    # 1
    if report.parse_error or report.schema_invalid:
        return TerminalOutcome(Terminal.REFUSAL, "ParseError/SchemaInvalid")
    # 2
    if report.unsupported_semantics and report.oracle_route:
        return TerminalOutcome(Terminal.ORACLE_NEEDED, "UnsupportedSemantics")
    # 3
    if report.evidence_ceiling_exceeded:
        return TerminalOutcome(Terminal.REPAIR, "EvidenceCeilingExceeded")
    # 4
    if report.forbidden_mutation:
        return TerminalOutcome(Terminal.REFUSAL, "ForbiddenMutation")
    # 5
    if (
        report.tie_policy_missing
        or report.terminal_mismatch
        or report.suboptimal
        or report.missing_witness
        or report.repairable_boundary_violation
    ):
        return TerminalOutcome(Terminal.REPAIR, "RepairableViolation")
    # 6
    if report.local_invalid_no_repair:
        return TerminalOutcome(Terminal.REFUSAL, "LocalInvalidNoRepair")
    # 7
    if report.local_green and report.global_green and report.terminal_claim_ok:
        return TerminalOutcome(
            Terminal.CERTIFICATE, "LocalGreen∧GlobalGreen∧TerminalClaimOK"
        )
    # 8 fallback
    if report.oracle_route:
        return TerminalOutcome(
            Terminal.ORACLE_NEEDED, "unmatched; oracle route declared"
        )
    return TerminalOutcome(Terminal.REFUSAL, "unmatched; no oracle route")
