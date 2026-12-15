"""Guard-only no-op Kleisli step (Rust: ``omega_pipelines::loop_step``).

Sealed rows are immutable. On acceptance the input row is propagated verbatim.
Positive Phi1 deltas, terminalizer bypass, and face mismatch are refused.
Authority effect is always None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from hashlib import blake2b
from typing import Any, Dict

from omega_types.refusal import Refusal, Result


@dataclass
class TerminalizedRow:
    """Immutable sealed row carrier (Python shadow of the Rust type)."""

    manifest_hash_hex: str
    phi1: str
    gamma2: str
    face: str = ""
    extras: Dict[str, Any] = field(default_factory=dict)


@dataclass
class MetaCandidate:
    proposed_phi1_delta: str = "0"
    bypass_terminalizer: bool = False
    face: str = ""
    proposed_payload: Dict[str, Any] = field(default_factory=dict)


@dataclass
class EpkResidualLedger:
    authority_effect: str = "None"
    residual: str = "Residual"
    audit: Dict[str, Any] = field(default_factory=dict)

    def authority_effect_none(self) -> bool:
        return self.authority_effect == "None"


def manifest_hash(material: bytes) -> str:
    """Blake2b-256 hex of sealed-row material (Python stand-in for blake3)."""
    return blake2b(material, digest_size=32).hexdigest()


def loop_step(
    row: TerminalizedRow,
    candidate: MetaCandidate,
) -> Result[tuple[TerminalizedRow, EpkResidualLedger]]:
    """
    Guard-only Kleisli step.

    Refuses on positive Phi1 delta, terminalizer bypass, or face mismatch.
    On acceptance returns the same row + diagnostic ledger (no mutation).
    """
    if candidate.bypass_terminalizer:
        return Refusal("TerminalizerBypass")
    if candidate.face and row.face and candidate.face != row.face:
        return Refusal(
            "FaceMismatch", details={"row": row.face, "cand": candidate.face}
        )
    try:
        delta = float(candidate.proposed_phi1_delta)
    except (TypeError, ValueError):
        return Refusal("InvalidPhi1Delta", details=candidate.proposed_phi1_delta)
    if delta > 0:
        return Refusal("Phi1Increase", details=delta)

    ledger = EpkResidualLedger(
        authority_effect="None",
        residual="Residual",
        audit={
            "proposed_phi1_delta": candidate.proposed_phi1_delta,
            "output_phi1": row.phi1,
            "row_out_equals_row": True,
        },
    )
    return (row, ledger)


__all__ = [
    "TerminalizedRow",
    "MetaCandidate",
    "EpkResidualLedger",
    "manifest_hash",
    "loop_step",
]
