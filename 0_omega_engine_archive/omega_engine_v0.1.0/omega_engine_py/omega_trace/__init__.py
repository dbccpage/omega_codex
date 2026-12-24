"""omega_trace — Python twin of ``omega_engine/crates/omega_trace``.

Surfaces
--------
1. **RunTrace carrier** (Rust ``trace`` + ``trace_types``): epistemic run record,
   boundary snapshots, obstruction diagnostics, artifact id helpers.
2. **ComparisonLossLedger** (legacy spine §11 helper): append-only loss ledger.

AuthorityEffect: None. Diagnostic only; mints no authority.
"""

from __future__ import annotations

from typing import Any, Dict, List
import hashlib

from .run_trace import (
    BoundarySnapshot,
    BoundaryTrace,
    EvaluationGraph,
    NodeLabel,
    ObstructionDiagnostics,
    OffDiagonalCoherence,
    PerceptionSnapshot,
    RunTrace,
    SbeSnapshot,
    SbeTrace,
    TraceDensityDiagnostics,
    TraceStage,
    VerdictRecord,
)
from .trace_types import (
    TraceArtifactId,
    TraceArtifactIdError,
    TraceConfig,
    TraceConfigError,
    TracePaths,
    TracePathsError,
)


class ComparisonLossLedger:
    """Ordered, append-only, replayable, content-addressed Comparison Loss Ledger."""

    def __init__(self) -> None:
        self.entries: List[Dict[str, Any]] = []

    def record_loss(
        self, loss_val: float, source_layer: int, target_layer: int
    ) -> None:
        if loss_val < 0:
            raise ValueError(f"Loss values must be non-negative, got {loss_val}")
        self.entries.append(
            {
                "loss": float(loss_val),
                "source": int(source_layer),
                "target": int(target_layer),
                "sequence": len(self.entries),
            }
        )

    def deterministic_hash(self) -> str:
        hasher = hashlib.sha256()
        for entry in self.entries:
            val_str = (
                f"{entry['sequence']}:{entry['loss']}:"
                f"{entry['source']}->{entry['target']}\n"
            )
            hasher.update(val_str.encode("utf-8"))
        return hasher.hexdigest()

    def verify_order(self) -> bool:
        for i, entry in enumerate(self.entries):
            if entry["sequence"] != i:
                return False
        return True

    def __repr__(self) -> str:
        return f"ComparisonLossLedger(entries={self.entries!r})"


__all__ = [
    "RunTrace",
    "PerceptionSnapshot",
    "BoundarySnapshot",
    "SbeSnapshot",
    "OffDiagonalCoherence",
    "VerdictRecord",
    "ObstructionDiagnostics",
    "EvaluationGraph",
    "NodeLabel",
    "TraceStage",
    "TraceDensityDiagnostics",
    "SbeTrace",
    "BoundaryTrace",
    "TraceConfig",
    "TraceConfigError",
    "TraceArtifactId",
    "TraceArtifactIdError",
    "TracePaths",
    "TracePathsError",
    "ComparisonLossLedger",
]
