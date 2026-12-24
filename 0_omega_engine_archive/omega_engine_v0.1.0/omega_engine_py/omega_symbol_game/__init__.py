"""Symbol Game package — Python is ORCHESTRATOR / BETA only.

PROD mechanical packetization, catalog SpecializedLocal deciders, sparse
admission, and sealed TypedOmegaPacket realization live in Rust:
`omega_engine/crates/omega_symbol_game`.

Python owns YAML multi-mode prompts, research packet helpers, and optional
orchestration. It does **not** implement PROD `lp` fidelity or cochain Φ₁.
Heuristic residual scores in `runtime_v1` are **prose-constraint diagnostics**,
never ExactPhi1 certificates and never GTLA seals.

AuthorityEffect: None throughout.
"""

from pathlib import Path as Path
from typing import Any as Any, Dict as Dict

PACKAGE_ROOT = Path(__file__).resolve().parent


def symbol_game_yaml_root() -> Path:
    """Return the package-owned Symbol Game controller/template directory."""
    return PACKAGE_ROOT / "yaml"


def symbol_game_runs_root() -> Path:
    """Return the package-owned checked-in example-run directory."""
    return PACKAGE_ROOT / "runs"


from .research_packets import (  # noqa: E402
    ClaimKind,
    CorpusFileRef,
    EvidenceCeiling,
    FrozenCorpus,
    ResearchClaim,
    ResearchMode,
    ResearchProposal,
    ResearchSeedPacket,
    ResearchStepPacket,
    StepRealization,
)
from .runtime_v1 import (  # noqa: E402
    ObstructionMemoryV1,
    SymbolGameOutcomeV1,
    SymbolGameRefusalCode,
    SymbolGameRequestV1,
    SymbolGameTerminal,
    SymbolGameTraceEventV1,
    SymbolGameTraceV1,
    run_symbol_game_v1,
    solve_code_rewrite_packet,
)


class SymbolPacketFamily:
    """Symbol Game packet family specification (shape metadata only in Python)."""

    def __init__(self, family_name: str, class_type: str) -> None:
        self.family_name = family_name
        self.class_type = class_type


def lp_to_routed_seed(lp_text: str) -> Dict[str, Any]:
    """PROD `lp` adaptation is Rust-only.

    Raises:
        NotImplementedError: always — use `crates/omega_symbol_game::solve_lp_packet`.
    """
    raise NotImplementedError(
        "lp_to_routed_seed is not implemented in Python (stub removed). "
        "PROD path: omega_engine/crates/omega_symbol_game::solve_lp_packet / "
        "lp_to_routed_seed. Python is orchestrator/beta only."
    )


__all__ = [
    "ClaimKind",
    "CorpusFileRef",
    "EvidenceCeiling",
    "FrozenCorpus",
    "ObstructionMemoryV1",
    "PACKAGE_ROOT",
    "ResearchClaim",
    "ResearchMode",
    "ResearchProposal",
    "ResearchSeedPacket",
    "ResearchStepPacket",
    "StepRealization",
    "SymbolGameOutcomeV1",
    "SymbolGameRefusalCode",
    "SymbolGameRequestV1",
    "SymbolGameTerminal",
    "SymbolGameTraceEventV1",
    "SymbolGameTraceV1",
    "SymbolPacketFamily",
    "lp_to_routed_seed",
    "run_symbol_game_v1",
    "solve_code_rewrite_packet",
    "symbol_game_runs_root",
    "symbol_game_yaml_root",
]
