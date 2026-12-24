"""Evidence-only certifier adapters for deterministic replay packets."""

from __future__ import annotations as annotations

from dataclasses import dataclass as dataclass
from typing import Any as Any, Callable as Callable

from omega_contract_core.kinds import AuthorityEffect as AuthorityEffect
from omega_replay import (
    DescentWitness as DescentWitness,
    ReplayTracePacket as ReplayTracePacket,
)
from omega_types.refusal import Result as Result


@dataclass(frozen=True)
class FOCRealCert:
    """Bind one replay trace packet to its recomputed descent witness.

    This is local evidence only. It cannot authorize or promote a result.
    """

    packet: ReplayTracePacket
    verification_witness: DescentWitness
    authority_effect: AuthorityEffect = AuthorityEffect.None_

    def __post_init__(self) -> None:
        if not isinstance(self.packet, ReplayTracePacket):
            raise TypeError("FOCRealCert requires a ReplayTracePacket")
        if not isinstance(self.verification_witness, DescentWitness):
            raise TypeError("FOCRealCert requires a DescentWitness")
        if self.authority_effect is not AuthorityEffect.None_:
            raise ValueError("FOCRealCert must carry AuthorityEffect::None")
        if self.verification_witness.replay_hash != self.packet.replay_hash:
            raise ValueError("certificate witness is not bound to the packet")


class VerificationFunctor:
    """Verification adapter returning a typed result from an external checker."""

    def __init__(self, checker: Callable[[Any], Result[Any]]) -> None:
        self.checker = checker

    def __call__(self, packet: Any) -> Result[Any]:
        return self.checker(packet)


@dataclass(frozen=True)
class CheckedPacket:
    """Evidence-only checked packet; never an authority constructor."""

    cert: FOCRealCert

    def __post_init__(self) -> None:
        if not isinstance(self.cert, FOCRealCert):
            raise TypeError("CheckedPacket requires an FOCRealCert")
        if self.cert.authority_effect is not AuthorityEffect.None_:
            raise ValueError("CheckedPacket must carry AuthorityEffect::None")

    @property
    def packet(self) -> ReplayTracePacket:
        return self.cert.packet

    @property
    def authority_effect(self) -> AuthorityEffect:
        return AuthorityEffect.None_

    @property
    def replay_hash(self) -> str:
        return self.cert.verification_witness.replay_hash


__all__ = ["FOCRealCert", "VerificationFunctor", "CheckedPacket"]
