"""Paper-sweep general solver: EXACT / STRUCTURAL / UNRESOLVED routing.

Object-level paper cochains (C0/C1/C2, d0/d1, Q1, Phi1, Gamma2) remain
NOT_CONSTRUCTED for the Constitutive Succession pilot. Structural claim-defect
traces may still run without invoking the Crucible or spectral solvers.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping, Optional

from omega_research_engine.paper_obstruction_trace import (
    PaperObstructionTrace,
    RealizationStatus,
)
from omega_research_engine.paper_resolution import PaperRepairProposal
from omega_symbol_game.research_packets import digest_payload


class SolverMode(str, Enum):
    EXACT = "EXACT"
    STRUCTURAL = "STRUCTURAL"
    UNRESOLVED = "UNRESOLVED"


class GeneralSolverRefusal(ValueError):
    """Typed refusal when a solver mode is misapplied."""


@dataclass(frozen=True)
class SolverReceipt:
    mode: SolverMode
    source_sha256: str
    cochain_realization: str
    object_level_fields: Mapping[str, str]
    crucible_invoked: bool
    q_solvers_invoked: bool
    obstruction_deletion_claimed: bool
    structural_trace_sha256: Optional[str]
    proposal_sha256: Optional[str]
    notes: str
    authority_effect: str = "None"
    schema_version: str = "omega.paper_sweep.general_solver_receipt.v1"

    def canonical_payload(self) -> dict[str, Any]:
        return {
            "authority_effect": self.authority_effect,
            "cochain_realization": self.cochain_realization,
            "crucible_invoked": self.crucible_invoked,
            "mode": self.mode.value,
            "notes": self.notes,
            "object_level_fields": dict(self.object_level_fields),
            "obstruction_deletion_claimed": self.obstruction_deletion_claimed,
            "proposal_sha256": self.proposal_sha256,
            "q_solvers_invoked": self.q_solvers_invoked,
            "schema_version": self.schema_version,
            "source_sha256": self.source_sha256,
            "structural_trace_sha256": self.structural_trace_sha256,
        }

    @property
    def receipt_sha256(self) -> str:
        return digest_payload(self.canonical_payload())


_NOT_CONSTRUCTED = {
    "C0": "NOT_CONSTRUCTED",
    "C1": "NOT_CONSTRUCTED",
    "C2": "NOT_CONSTRUCTED",
    "d0": "NOT_CONSTRUCTED",
    "d1": "NOT_CONSTRUCTED",
    "Q1": "NOT_CONSTRUCTED",
    "Phi1": "NOT_CONSTRUCTED",
    "Gamma2": "NOT_CONSTRUCTED",
}


def classify_paper_solver_mode(trace: PaperObstructionTrace) -> SolverMode:
    """Map paper cochain realization to solver mode.

    EXACT requires source-bound finite matrices (not available in this pilot).
    UNRESOLVED is the paper's declared cochain realization.
    STRUCTURAL is used for claim-defect repair traces only.
    """
    if trace.cochain_realization is RealizationStatus.UNRESOLVED:
        return SolverMode.UNRESOLVED
    if trace.cochain_realization is RealizationStatus.STRUCTURAL:
        return SolverMode.STRUCTURAL
    if trace.cochain_realization is RealizationStatus.EXACT:
        raise GeneralSolverRefusal(
            "EXACT mode requires source-bound finite matrices; "
            "paper object cochain must not claim EXACT here"
        )
    raise GeneralSolverRefusal(f"unknown realization: {trace.cochain_realization}")


def run_general_solver(
    *,
    trace: PaperObstructionTrace,
    proposal: Optional[PaperRepairProposal] = None,
    allow_structural_overlay: bool = True,
) -> SolverReceipt:
    """Run the general solver under pilot constraints.

    UNRESOLVED never invokes the Crucible or Q solvers and never reports
    obstruction deletion of paper mathematics.
    """
    mode = classify_paper_solver_mode(trace)
    if mode is SolverMode.EXACT:
        raise GeneralSolverRefusal("EXACT diagnostics require source-bound matrices")

    # Structural overlay for claim defects is allowed without reclassifying
    # the paper's object cochain.
    structural_hash = trace.trace_sha256 if allow_structural_overlay else None
    proposal_hash = proposal.proposal_sha256 if proposal is not None else None

    if mode is SolverMode.UNRESOLVED:
        notes = (
            "Paper cochain realization is UNRESOLVED. Object-level C0/C1/C2, "
            "d0/d1, Q1, Phi1, Gamma2 remain NOT_CONSTRUCTED. No Crucible or Q "
            "solver was invoked. Structural claim-defect repair (if any) is "
            "not evidence for the paper mathematics."
        )
        return SolverReceipt(
            mode=mode,
            source_sha256=trace.source_sha256,
            cochain_realization=RealizationStatus.UNRESOLVED.value,
            object_level_fields=_NOT_CONSTRUCTED,
            crucible_invoked=False,
            q_solvers_invoked=False,
            obstruction_deletion_claimed=False,
            structural_trace_sha256=structural_hash,
            proposal_sha256=proposal_hash,
            notes=notes,
        )

    # STRUCTURAL path (claim defects only).
    notes = (
        "STRUCTURAL mode retains typed maps and obligations without algebraic "
        "classification of an object cochain."
    )
    return SolverReceipt(
        mode=SolverMode.STRUCTURAL,
        source_sha256=trace.source_sha256,
        cochain_realization=RealizationStatus.STRUCTURAL.value,
        object_level_fields=_NOT_CONSTRUCTED,
        crucible_invoked=False,
        q_solvers_invoked=False,
        obstruction_deletion_claimed=False,
        structural_trace_sha256=structural_hash,
        proposal_sha256=proposal_hash,
        notes=notes,
    )


__all__ = [
    "GeneralSolverRefusal",
    "SolverMode",
    "SolverReceipt",
    "classify_paper_solver_mode",
    "run_general_solver",
]
