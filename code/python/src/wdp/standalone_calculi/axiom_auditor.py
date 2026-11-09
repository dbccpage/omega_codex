"""Axiom auditing and constructive boundary firewall for Lean 4 modules.

AuthorityEffect: None; exact constructive verifier mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re

from ..core import Accepted, Outcome, RefusalCode, Refused

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


@dataclass(frozen=True)
class AxiomAuditReport:
    """Audit report for Lean 4 module axiom census."""
    module_name: str
    allowed_axioms_only: bool
    sorries_found: int
    axioms_found: tuple[str, ...]


def audit_lean_axiom_file(file_path: Path | str) -> Outcome[AxiomAuditReport]:
    """Audit a Lean 4 file or axiom report text for sorries and unprincipled axioms."""
    p = Path(file_path)
    if not p.is_file():
        return Refused(RefusalCode.INVALID_INPUT, f"File not found: {p}")

    text = p.read_text(encoding="utf-8", errors="ignore")

    # Count real sorry tokens (outside comments)
    sorries = 0
    for line in text.splitlines():
        s = line.strip()
        if not s.startswith("--") and not s.startswith("/-") and not s.startswith("*"):
            if re.search(r"\bsorry\b", s):
                sorries += 1

    # Extract axioms from #print axioms output or annotations
    axioms_found = set(re.findall(r"\b(propext|Quot\.sound|Classical\.choice)\b", text))
    other_axioms = set(re.findall(r"depends on axioms:\s*\[(.*?)\]", text))
    for m in other_axioms:
        for ax in m.split(","):
            ax_clean = ax.strip()
            if ax_clean:
                axioms_found.add(ax_clean)

    disallowed = [ax for ax in axioms_found if ax not in ALLOWED_AXIOMS]
    allowed_only = (len(disallowed) == 0) and (sorries == 0)

    report = AxiomAuditReport(
        module_name=p.stem,
        allowed_axioms_only=allowed_only,
        sorries_found=sorries,
        axioms_found=tuple(sorted(axioms_found)),
    )
    if not allowed_only:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Disallowed axioms {disallowed} or {sorries} sorries in {p.name}")

    return Accepted(report)


def audit_all_wdp_axioms(directory: Path | str) -> Outcome[dict[str, AxiomAuditReport]]:
    """Audit all Lean files in a directory."""
    d = Path(directory)
    if not d.is_dir():
        return Refused(RefusalCode.INVALID_INPUT, f"Directory not found: {d}")

    reports: dict[str, AxiomAuditReport] = {}
    for f in sorted(d.glob("*.lean")):
        res = audit_lean_axiom_file(f)
        if res.is_ok:
            reports[f.stem] = res.value
        else:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Module {f.name} failed audit: {res.message}")

    return Accepted(reports)
