"""Bounded convergence controls (Rust: ``omega_pipelines::bounded_rewrite``)."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, List, Protocol

from .loop_step import TerminalizedRow
from .rewrite_scheduler import ExactRewriteDiagnostic, ExactRewriteError
from .gtoc_gtla import GtocExactInput


@dataclass(frozen=True)
class BoundedRewritePolicy:
    max_attempts: int
    max_steps: int


class BoundedRewriteTerminal:
    ExactRepair = "ExactRepair"
    StabilizedSurvivor = "StabilizedSurvivor"
    Stagnation = "Stagnation"
    RetryExhausted = "RetryExhausted"
    CycleDetected = "CycleDetected"
    ObserverRefused = "ObserverRefused"


class RewriteObserver(Protocol):
    def accepts(self, diagnostic: ExactRewriteDiagnostic) -> bool: ...


@dataclass
class BoundedRewriteResult:
    final_row: TerminalizedRow
    diagnostics: List[ExactRewriteDiagnostic] = field(default_factory=list)
    terminal: str = BoundedRewriteTerminal.Stagnation
    attempts: int = 0
    rejected_attempts: List[str] = field(default_factory=list)
    authority_effect: str = "None"


def run_bounded_rewrite(
    initial: TerminalizedRow,
    proposals: List[GtocExactInput],
    policy: BoundedRewritePolicy,
    observer: Callable[[ExactRewriteDiagnostic], bool],
) -> BoundedRewriteResult:
    """Bounded rewrite loop (Python shadow; exact descent owned by Rust)."""
    from .rewrite_scheduler import schedule_exact_rewrite

    row = initial
    diagnostics: List[ExactRewriteDiagnostic] = []
    rejected: List[str] = []
    attempts = 0
    seen = {initial.manifest_hash_hex}

    for proposal in proposals:
        if attempts >= policy.max_attempts:
            return BoundedRewriteResult(
                final_row=row,
                diagnostics=diagnostics,
                terminal=BoundedRewriteTerminal.RetryExhausted,
                attempts=attempts,
                rejected_attempts=rejected,
            )
        attempts += 1
        try:
            new_row, diag = schedule_exact_rewrite(row, proposal)
        except ExactRewriteError as exc:
            rejected.append(str(exc))
            continue
        if not observer(diag):
            rejected.append("ObserverRefused")
            return BoundedRewriteResult(
                final_row=row,
                diagnostics=diagnostics + [diag],
                terminal=BoundedRewriteTerminal.ObserverRefused,
                attempts=attempts,
                rejected_attempts=rejected,
            )
        if new_row.manifest_hash_hex in seen:
            return BoundedRewriteResult(
                final_row=row,
                diagnostics=diagnostics + [diag],
                terminal=BoundedRewriteTerminal.CycleDetected,
                attempts=attempts,
                rejected_attempts=rejected,
            )
        seen.add(new_row.manifest_hash_hex)
        diagnostics.append(diag)
        row = new_row
        if diag.diagnostic_class == "Exact":
            return BoundedRewriteResult(
                final_row=row,
                diagnostics=diagnostics,
                terminal=BoundedRewriteTerminal.ExactRepair,
                attempts=attempts,
                rejected_attempts=rejected,
            )
        if len(diagnostics) >= policy.max_steps:
            break

    terminal = (
        BoundedRewriteTerminal.StabilizedSurvivor
        if diagnostics
        else BoundedRewriteTerminal.Stagnation
    )
    return BoundedRewriteResult(
        final_row=row,
        diagnostics=diagnostics,
        terminal=terminal,
        attempts=attempts,
        rejected_attempts=rejected,
    )


__all__ = [
    "BoundedRewritePolicy",
    "BoundedRewriteTerminal",
    "RewriteObserver",
    "BoundedRewriteResult",
    "run_bounded_rewrite",
]
