"""Obstruction-native branch search over candidate residual transitions.

Faithful port of ``crates/omega_engines/src/obstruction_branch_search.rs``.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from enum import Enum
from typing import List, Optional

from omega_contracts import AuthorityEffect
from .quantum.residual_density_bridge import (
    branch_residual_search_report,
    BranchResidualCandidate,
    BranchResidualSearchReport,
)


@dataclass(frozen=True)
class ObstructionSearchPoint:
    phi1: float
    gamma2: float
    xi: Optional[float] = None

    def validate(self, role: str) -> None:
        if not math.isfinite(self.phi1) or self.phi1 < 0.0:
            raise ValueError(f"{role} Phi1 must be finite and nonnegative")
        if not math.isfinite(self.gamma2) or self.gamma2 < 0.0:
            raise ValueError(f"{role} Gamma2 must be finite and nonnegative")
        if self.xi is not None:
            if not math.isfinite(self.xi) or self.xi < 0.0:
                raise ValueError(f"{role} Xi must be finite and nonnegative")


@dataclass
class ObstructionBranchCandidate:
    label: str
    after: ObstructionSearchPoint
    provenance: str


@dataclass(frozen=True)
class ObstructionBranchSearchConfig:
    phi_tol: float = 1e-12
    gamma_tol: float = 1e-12
    xi_tol: float = 1e-12

    @classmethod
    def default(cls) -> ObstructionBranchSearchConfig:
        return cls()

    def validate(self) -> None:
        if not math.isfinite(self.phi_tol) or self.phi_tol < 0.0:
            raise ValueError("Phi1 tolerance must be finite and nonnegative")
        if not math.isfinite(self.gamma_tol) or self.gamma_tol < 0.0:
            raise ValueError("Gamma2 tolerance must be finite and nonnegative")
        if not math.isfinite(self.xi_tol) or self.xi_tol < 0.0:
            raise ValueError("Xi tolerance must be finite and nonnegative")


class ObstructionImprovementTier(Enum):
    Phi1 = "Phi1"
    Gamma2 = "Gamma2"
    Xi = "Xi"
    None_ = "None"


class ObstructionBranchVerdict(Enum):
    StrictDescent = "StrictDescent"
    RejectedNoDescent = "RejectedNoDescent"


@dataclass
class ObstructionBranchCandidateReport:
    label: str
    provenance: str
    after: ObstructionSearchPoint
    verdict: ObstructionBranchVerdict
    improvement_tier: ObstructionImprovementTier
    proposal_mass: float
    proposal_probability: float
    rank: int
    authority_effect: AuthorityEffect


@dataclass
class ObstructionBranchSearchReport:
    before: ObstructionSearchPoint
    candidates: List[ObstructionBranchCandidateReport]
    branch_density: Optional[BranchResidualSearchReport]
    best_descent_candidate: Optional[int]
    authority_effect: AuthorityEffect


def obstruction_branch_search_report(
    before: ObstructionSearchPoint,
    candidates: List[ObstructionBranchCandidate],
    config: ObstructionBranchSearchConfig,
) -> ObstructionBranchSearchReport:
    config.validate()
    before.validate("before")

    if not candidates:
        return ObstructionBranchSearchReport(
            before=before,
            candidates=[],
            branch_density=None,
            best_descent_candidate=None,
            authority_effect=AuthorityEffect.None_,
        )

    reports = []
    for index, candidate in enumerate(candidates):
        if not candidate.label or not candidate.label.strip():
            raise ValueError(f"branch candidate {index} label must be non-empty")
        candidate.after.validate("candidate")
        improvement_tier, proposal_mass = improvement_mass_fn(
            before, candidate.after, config
        )
        verdict = (
            ObstructionBranchVerdict.RejectedNoDescent
            if improvement_tier == ObstructionImprovementTier.None_
            else ObstructionBranchVerdict.StrictDescent
        )
        reports.append(
            ObstructionBranchCandidateReport(
                label=candidate.label,
                provenance=candidate.provenance,
                after=candidate.after,
                verdict=verdict,
                improvement_tier=improvement_tier,
                proposal_mass=proposal_mass,
                proposal_probability=0.0,
                rank=0,
                authority_effect=AuthorityEffect.None_,
            )
        )

    proposal_candidates = [
        BranchResidualCandidate(label=r.label, proposal_mass=r.proposal_mass)
        for r in reports
    ]
    branch_density = branch_residual_search_report(proposal_candidates)

    if branch_density is not None:
        for report, branch in zip(reports, branch_density.candidates):
            report.proposal_probability = branch.proposal_probability
            report.rank = branch.rank

    # Find the best descent candidate (StrictDescent with highest proposal_mass, breaking ties with larger index)
    best_idx = None
    best_val = -1.0
    for idx, report in enumerate(reports):
        if report.verdict == ObstructionBranchVerdict.StrictDescent:
            if (
                best_idx is None
                or report.proposal_mass > best_val
                or (abs(report.proposal_mass - best_val) < 1e-15 and idx > best_idx)
            ):
                best_idx = idx
                best_val = report.proposal_mass

    return ObstructionBranchSearchReport(
        before=before,
        candidates=reports,
        branch_density=branch_density,
        best_descent_candidate=best_idx,
        authority_effect=AuthorityEffect.None_,
    )


def improvement_mass_fn(
    before: ObstructionSearchPoint,
    after: ObstructionSearchPoint,
    config: ObstructionBranchSearchConfig,
) -> tuple[ObstructionImprovementTier, float]:
    if after.phi1 + config.phi_tol < before.phi1:
        return (
            ObstructionImprovementTier.Phi1,
            max(before.phi1 - after.phi1, 0.0),
        )

    if abs(after.phi1 - before.phi1) > config.phi_tol:
        return (ObstructionImprovementTier.None_, 0.0)

    if after.gamma2 + config.gamma_tol < before.gamma2:
        return (
            ObstructionImprovementTier.Gamma2,
            max(before.gamma2 - after.gamma2, 0.0),
        )

    if abs(after.gamma2 - before.gamma2) > config.gamma_tol:
        return (ObstructionImprovementTier.None_, 0.0)

    if before.xi is not None and after.xi is not None:
        if after.xi + config.xi_tol < before.xi:
            return (
                ObstructionImprovementTier.Xi,
                max(before.xi - after.xi, 0.0),
            )

    return (ObstructionImprovementTier.None_, 0.0)
