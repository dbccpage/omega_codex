"""Domain Ports package for the Symbol Game bounded context."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .cec_bridge import ICecBridgeAdapter
    from .code_change_repository import ICodeChangeRepository
    from .event_dispatcher import DomainEventDispatcherPort
    from .exact_ports import ExactDigestPort, ExactFunctionalPort, ExactHolonomyPort, ExactHomologyPort, ExactLinearAlgebraPort, ExactPharmacyPort, RetractionEnginePort, get_retraction_port, set_retraction_port
    from .operad_ports import IOperadRouter, IPlanarGraftEvaluator
    from .ports import CanonicalSerializerProtocol, EvaluatorPort, IEventBus, IResearchRepository, IOutbox, ObstructionLedgerProtocol, PacketEnvelopeProtocol, ProjectorPort, SolverPort, StoragePort
    from .prompt_repository import IPromptRepository
    from .scoring_port import IScoringEvaluator
    from .turn_driver_journal import ITurnDriverJournal
    from .turn_repository import ITurnRepository
    from .ast_cochain_ports import IAstDependencyParser, ILggrArbiter
    from .flagship_ports import ExactDualLpPort, LeanKernelBridgePort, ProcessSandboxPort
    from .pfp_ports import (
        GenesisCycleSolverPort,
        PfpDemoCatalogPort,
        PfpDemoRunnerPort,
        PfpGateEvaluatorPort,
        PfpHostVerifierPort,
        PfpJudgeAuditPort,
        PfpLlmProviderPort,
        PfpSolverPort,
        PfpStoragePort,
    )

__all__ = [
    'CanonicalSerializerProtocol',
    'DomainEventDispatcherPort',
    'EvaluatorPort',
    'ExactDigestPort',
    'ExactDualLpPort',
    'ExactFunctionalPort',
    'ExactHolonomyPort',
    'ExactHomologyPort',
    'ExactLinearAlgebraPort',
    'ExactPharmacyPort',
    'GenesisCycleSolverPort',
    'IAstDependencyParser',
    'ICecBridgeAdapter',
    'ICodeChangeRepository',
    'IEventBus',
    'ILearningRepository',
    'ILggrArbiter',
    'IOperadRouter',
    'IOutbox',
    'IPlanarGraftEvaluator',
    'IPromptRepository',
    'IResearchRepository',
    'IScoringEvaluator',
    'ITurnDriverJournal',
    'ITurnRepository',
    'LeanKernelBridgePort',
    'ObstructionLedgerProtocol',
    'PacketEnvelopeProtocol',
    'PfpDemoCatalogPort',
    'PfpDemoRunnerPort',
    'PfpGateEvaluatorPort',
    'PfpHostVerifierPort',
    'PfpJudgeAuditPort',
    'PfpLlmProviderPort',
    'PfpSolverPort',
    'PfpStoragePort',
    'ProcessSandboxPort',
    'ProjectorPort',
    'RetractionEnginePort',
    'SolverPort',
    'StoragePort',
    'get_retraction_port',
    'set_retraction_port',
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'GenesisCycleSolverPort': ('.pfp_ports', 'GenesisCycleSolverPort'),
    'PfpDemoCatalogPort': ('.pfp_ports', 'PfpDemoCatalogPort'),
    'PfpDemoRunnerPort': ('.pfp_ports', 'PfpDemoRunnerPort'),
    'PfpGateEvaluatorPort': ('.pfp_ports', 'PfpGateEvaluatorPort'),
    'PfpHostVerifierPort': ('.pfp_ports', 'PfpHostVerifierPort'),
    'PfpJudgeAuditPort': ('.pfp_ports', 'PfpJudgeAuditPort'),
    'PfpLlmProviderPort': ('.pfp_ports', 'PfpLlmProviderPort'),
    'PfpSolverPort': ('.pfp_ports', 'PfpSolverPort'),
    'PfpStoragePort': ('.pfp_ports', 'PfpStoragePort'),
    'ICecBridgeAdapter': ('.cec_bridge', 'ICecBridgeAdapter'),
    'ICodeChangeRepository': ('.code_change_repository', 'ICodeChangeRepository'),
    'DomainEventDispatcherPort': ('.event_dispatcher', 'DomainEventDispatcherPort'),
    'ExactDigestPort': ('.exact_ports', 'ExactDigestPort'),
    'ExactFunctionalPort': ('.exact_ports', 'ExactFunctionalPort'),
    'ExactHolonomyPort': ('.exact_ports', 'ExactHolonomyPort'),
    'ExactHomologyPort': ('.exact_ports', 'ExactHomologyPort'),
    'ExactLinearAlgebraPort': ('.exact_ports', 'ExactLinearAlgebraPort'),
    'ExactPharmacyPort': ('.exact_ports', 'ExactPharmacyPort'),
    'RetractionEnginePort': ('.exact_ports', 'RetractionEnginePort'),
    'get_retraction_port': ('.exact_ports', 'get_retraction_port'),
    'set_retraction_port': ('.exact_ports', 'set_retraction_port'),
    'IOperadRouter': ('.operad_ports', 'IOperadRouter'),
    'IPlanarGraftEvaluator': ('.operad_ports', 'IPlanarGraftEvaluator'),
    'CanonicalSerializerProtocol': ('.ports', 'CanonicalSerializerProtocol'),
    'EvaluatorPort': ('.ports', 'EvaluatorPort'),
    'IEventBus': ('.ports', 'IEventBus'),
    'IOutbox': ('.ports', 'IOutbox'),
    'ObstructionLedgerProtocol': ('.ports', 'ObstructionLedgerProtocol'),
    'PacketEnvelopeProtocol': ('.ports', 'PacketEnvelopeProtocol'),
    'ProjectorPort': ('.ports', 'ProjectorPort'),
    'SolverPort': ('.ports', 'SolverPort'),
    'StoragePort': ('.ports', 'StoragePort'),
    'IPromptRepository': ('.prompt_repository', 'IPromptRepository'),
    'IResearchRepository': ('.ports', 'IResearchRepository'),
    'IScoringEvaluator': ('.scoring_port', 'IScoringEvaluator'),
    'ITurnDriverJournal': ('.turn_driver_journal', 'ITurnDriverJournal'),
    'ITurnRepository': ('.turn_repository', 'ITurnRepository'),
    'IAstDependencyParser': ('.ast_cochain_ports', 'IAstDependencyParser'),
    'ILggrArbiter': ('.ast_cochain_ports', 'ILggrArbiter'),
    'ExactDualLpPort': ('.flagship_ports', 'ExactDualLpPort'),
    'LeanKernelBridgePort': ('.flagship_ports', 'LeanKernelBridgePort'),
    'ProcessSandboxPort': ('.flagship_ports', 'ProcessSandboxPort'),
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
