"""Algorithm Prime Triad and GENESIS Primitives Domain Models."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .anti_cheat_laws import AntiCheatHaltingLaws, AntiCheatViolation
    from .genesis_primitives import DirectedTwoSimplex, FidelityObstruction, LossLedger, PrimitiveDifference
    from .prime_triad import AdmittedPacket, CandidatePacket, MasterContinuationPredicate, PrimeDeclarationOrder, PrimeStage

__all__ = ['PrimeStage', 'PrimeDeclarationOrder', 'CandidatePacket', 'AdmittedPacket', 'MasterContinuationPredicate', 'AntiCheatHaltingLaws', 'AntiCheatViolation', 'PrimitiveDifference', 'DirectedTwoSimplex', 'FidelityObstruction', 'LossLedger']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'AntiCheatHaltingLaws': ('.anti_cheat_laws', 'AntiCheatHaltingLaws'),
    'AntiCheatViolation': ('.anti_cheat_laws', 'AntiCheatViolation'),
    'DirectedTwoSimplex': ('.genesis_primitives', 'DirectedTwoSimplex'),
    'FidelityObstruction': ('.genesis_primitives', 'FidelityObstruction'),
    'LossLedger': ('.genesis_primitives', 'LossLedger'),
    'PrimitiveDifference': ('.genesis_primitives', 'PrimitiveDifference'),
    'AdmittedPacket': ('.prime_triad', 'AdmittedPacket'),
    'CandidatePacket': ('.prime_triad', 'CandidatePacket'),
    'MasterContinuationPredicate': ('.prime_triad', 'MasterContinuationPredicate'),
    'PrimeDeclarationOrder': ('.prime_triad', 'PrimeDeclarationOrder'),
    'PrimeStage': ('.prime_triad', 'PrimeStage'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
