"""Compilation result produced by operadic pipeline reduction.

AuthorityEffect: None
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .compilation_witness import CompilationWitness


@dataclass(frozen=True, slots=True)
class CompilationResult:
    """The result of quotient pipeline compilation with attached witness."""

    stages: tuple[Any, ...]
    witness: CompilationWitness
    token_cost: int = 0
    trace_digest: str = ""
    holds_on: tuple[str, ...] = ()
    supplies_terms: tuple[str, ...] = ()

    @property
    def reduced_stages(self) -> tuple[Any, ...]:
        return self.stages

    def to_receipt(self, receipt_id: str) -> dict[str, Any]:
        """Emit an AuthorityEffect: None receipt carrying holds_on and supplies_terms."""
        return {
            "schema_version": "oewas.compilation-receipt.v1",
            "receipt_id": receipt_id,
            "trace_digest": self.trace_digest,
            "holds_on": list(self.holds_on),
            "supplies_terms": list(self.supplies_terms),
            "authority_effect": "None",
        }
