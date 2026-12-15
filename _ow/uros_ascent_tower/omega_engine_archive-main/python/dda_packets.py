"""DDA Packet Taxonomy: ProposalEnvelope, FidelityPacket, ObstructionDescentPacket, CochainComplexData."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Any


@dataclass
class ProposalEnvelope:
    proposal_id: str
    family_id: str
    carrier_manifest_sha256: str
    payload_sha256: str
    ephemeral_payload_ref: str
    declared_dependencies: List[str] = field(default_factory=list)
    protected_boundaries: List[str] = field(default_factory=list)
    od_depth: Optional[str] = None
    authority_effect: str = "None"


@dataclass
class CochainComplexData:
    c0_nodes: List[str]
    d0_edges: List[tuple]
    c1_values: Dict[str, float]
    d1_zero_rel_satisfied: bool = True
    weighted_l1_norm: float = 0.0


@dataclass
class ObstructionDescentPacket:
    odp_id: str
    complex_data: CochainComplexData
    observer_profile: str
    norm_config: str = "L1_WEIGHTED"
    authority_effect: str = "None"


@dataclass
class FidelityPacket:
    proposal_envelope: ProposalEnvelope
    family_verifier_id: str
    shape_check_passed: bool
    semantic_check_passed: bool
    fidelity_report: str
    authority_effect: str = "None"


def assert_packet_type_separation(pe: Any, fp: Any, odp: Any) -> None:
    """Runtime fence: the three packet types are distinct classes."""
    assert type(pe) is ProposalEnvelope
    assert type(fp) is FidelityPacket
    assert type(odp) is ObstructionDescentPacket
    assert pe is not fp and pe is not odp and fp is not odp


class DDATapeValidationError(ValueError):
    """Raised when a DDA tape violates grammar or terminal absorption rules."""

    pass


class DDATapeDFA:
    """Deterministic Finite Automaton for DDA letter tape validation.

    Alphabet: {E, R, C, I, L, Λ, D, M, T}
    Invariants:
    1. Valid alphabet characters only.
    2. Terminal T is an absorbing right identity: no letters allowed after T.
    3. Refusal M requires immediate T or exit.
    """

    VALID_ALPHABET = {"E", "R", "C", "I", "L", "Λ", "D", "M", "T", ".", " ", "-"}

    @classmethod
    def validate(cls, tape: str) -> bool:
        tokens = [c for c in tape if c not in (" ", ".", "-")]
        if not tokens:
            raise DDATapeValidationError("DDA tape cannot be empty.")

        terminal_seen = False
        for i, tok in enumerate(tokens):
            if tok not in cls.VALID_ALPHABET:
                raise DDATapeValidationError(
                    f"Invalid DDA letter '{tok}' at index {i}."
                )
            if terminal_seen:
                raise DDATapeValidationError(
                    f"T absorption rule violated: letter '{tok}' after terminal T at index {i}."
                )
            if tok == "T":
                terminal_seen = True
            elif tok == "M" and i < len(tokens) - 1 and tokens[i + 1] != "T":
                raise DDATapeValidationError(
                    f"Refusal letter M must be followed by terminal T, got '{tokens[i + 1]}'."
                )

        return True
