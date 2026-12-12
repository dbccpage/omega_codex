"""composition_root.py — Canonical Clean Architecture Composition Root.

AuthorityEffect: None.
Assembles concrete infrastructure adapters, repositories, and providers, wiring them
into domain ports, use cases, and presentation controllers via Dependency Injection.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any, Optional

from omega_engine_pfp.domain.entities.turn_driver_state import (
    EngineTurnStateV1,
    PromptPolicyV1,
)
from omega_engine_pfp.domain.immune.turn_loop_wiring import (
    TurnLoopImmuneCoordinator,
)
from omega_engine_pfp.domain.ports import (
    IEventBus,
    IOutbox,
    ITurnDriverJournal,
    PfpDemoRunnerPort,
    PfpGateEvaluatorPort,
    PfpLlmProviderPort,
    PfpSolverPort,
    PfpStoragePort,
)
from omega_engine_pfp.infrastructure.adapters import rust_immune_turn_loop as _immune_kernel  # noqa: F401  binds the immune kernel
from omega_engine_pfp.infrastructure.adapters.research_solvers import (
    build_airy_problem,
    build_coda_problem,
)
from omega_engine_pfp.infrastructure.events import (
    InMemoryEventBus,
    TransactionalOutbox,
)
from omega_engine_pfp.infrastructure.exact_math import ExactRationalSolver
from omega_engine_pfp.infrastructure.gate_evaluators import (
    WolandTribunalGateEvaluator,
)
from omega_engine_pfp.infrastructure.persistence.run_artifact_sink import (
    FilesystemRunArtifactSink,
)
from omega_engine_pfp.infrastructure.persistence.turn_driver_journal import (
    FileTurnDriverJournal,
)
from omega_engine_pfp.infrastructure.pilot_runners.pilot_dispatch import (
    UnifiedPfpDemoRunner,
)
from omega_engine_pfp.infrastructure.providers import (
    OfflineDeterministicPfpProvider,
    OpenRouterLiveProvider,
)
from omega_engine_pfp.infrastructure.storage import (
    PfpFileSystemStorageAdapter,
)
from omega_engine_pfp.use_cases.drive_turn import DriveTurnUseCase
from omega_engine_pfp.use_cases.symbol_turn_service import (
    SymbolGameExecutionService,
)

# ------------------------------------------------------------------------------
# Infrastructure Adapter Factories (Composition Boundaries)
# ------------------------------------------------------------------------------


def create_file_turn_driver_journal(trace_dir: Path | str) -> ITurnDriverJournal:
    """Instantiate a filesystem-backed turn driver journal adapter."""
    return FileTurnDriverJournal(Path(trace_dir))


def create_default_pfp_storage() -> PfpStoragePort:
    """Instantiate the default PFP filesystem storage adapter."""
    return PfpFileSystemStorageAdapter()


def create_default_pfp_provider() -> PfpLlmProviderPort:
    """Instantiate the default offline deterministic PFP provider."""
    return OfflineDeterministicPfpProvider()


def create_live_pfp_provider(**kwargs: Any) -> PfpLlmProviderPort:
    """Instantiate the accounted live OpenRouter PFP provider."""
    return OpenRouterLiveProvider(**kwargs)


def create_default_gate_evaluator() -> PfpGateEvaluatorPort:
    """Instantiate the default Woland Tribunal gate evaluator adapter."""
    return WolandTribunalGateEvaluator()


def create_default_pfp_solver() -> PfpSolverPort:
    """Instantiate the default exact rational solver adapter."""
    return ExactRationalSolver()


def create_default_demo_runner() -> PfpDemoRunnerPort:
    """Instantiate the default unified PFP demo runner adapter."""
    return UnifiedPfpDemoRunner()


def create_default_pipeline_runner() -> Any:
    """Instantiate the default native staged PFP pipeline runner."""
    from omega_engine_woland.infrastructure.pfp_staged_operad import (
        RunNativeStagedPfpUseCase,
    )

    return RunNativeStagedPfpUseCase()


def create_default_event_bus() -> IEventBus:
    """Instantiate the default in-memory event bus."""
    return InMemoryEventBus()


def create_default_outbox(event_bus: Optional[IEventBus] = None) -> IOutbox:
    """Instantiate the default transactional outbox adapter."""
    bus = event_bus or create_default_event_bus()
    return TransactionalOutbox(bus)


def build_narrative_emitter(target_dir: Path | str) -> Any:
    """Assemble and wire the UnifiedNarrativeScriptEmitter with pharmacy seeder and filesystem sink."""
    root = Path(target_dir)
    from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
        filesystem_catalog_bytes,
    )
    from omega_engine_pfp.domain.bridge.pharmacy_seeder import PharmacySeeder
    from omega_engine_pfp.domain.bridge.symbol_game_emitter import (
        UnifiedNarrativeScriptEmitter,
    )

    return UnifiedNarrativeScriptEmitter(
        artifact_sink=FilesystemRunArtifactSink(root),
        pharmacy_seeder=PharmacySeeder(
            root, byte_source=filesystem_catalog_bytes
        ),
    )


# ------------------------------------------------------------------------------
# Injected Controller Builders (Presentation Layer Assembly)
# ------------------------------------------------------------------------------


def build_turn_driver_controller(
    trace_dir: Path | str,
    state: EngineTurnStateV1,
    policy: PromptPolicyV1,
    host: Any | None = None,
    immune_coordinator: TurnLoopImmuneCoordinator | None = None,
    journal: ITurnDriverJournal | None = None,
    use_case: DriveTurnUseCase | None = None,
) -> Any:
    """Compose and return a fully wired TurnDriverController instance."""
    from omega_engine_pfp.controllers.turn_driver_controller import (
        TurnDriverController,
    )

    p_dir = Path(trace_dir)
    jnl = journal or create_file_turn_driver_journal(p_dir)
    return TurnDriverController(
        trace_dir=p_dir,
        state=state,
        policy=policy,
        host=host,
        immune_coordinator=immune_coordinator,
        journal=jnl,
        use_case=use_case,
    )


def build_pfp_controller(
    storage: Optional[PfpStoragePort] = None,
    provider: Optional[PfpLlmProviderPort] = None,
    gate_evaluator: Optional[PfpGateEvaluatorPort] = None,
    solver: Optional[PfpSolverPort] = None,
    demo_runner: Optional[PfpDemoRunnerPort] = None,
    pipeline_runner: Optional[Any] = None,
) -> Any:
    """Compose and return a fully wired PfpController instance."""
    from omega_engine_pfp.controllers.pfp_controller import PfpController

    return PfpController(
        storage=storage or create_default_pfp_storage(),
        provider=provider or create_default_pfp_provider(),
        gate_evaluator=gate_evaluator or create_default_gate_evaluator(),
        solver=solver or create_default_pfp_solver(),
        demo_runner=demo_runner or create_default_demo_runner(),
        pipeline_runner=pipeline_runner or create_default_pipeline_runner(),
    )


def build_symbol_game_controller(
    service: Optional[SymbolGameExecutionService] = None,
    use_case: Optional[Any] = None,
    target_dir: Optional[Path] = None,
) -> Any:
    """Compose and return a fully wired SymbolGameController instance."""
    from omega_engine_pfp.controllers.symbol_game_controller import (
        SymbolGameController,
    )

    return SymbolGameController(
        service=service,
        use_case=use_case,
        target_dir=target_dir,
    )


def build_symbol_game_engine(
    target_dir: Optional[Path] = None,
    event_bus: Optional[IEventBus] = None,
) -> Any:
    """Compose and return a fully wired SymbolGameEngine instance."""
    from omega_engine_pfp.controllers.symbol_game_engine import (
        SymbolGameEngine,
    )

    return SymbolGameEngine(
        target_dir=target_dir,
        event_bus=event_bus,
    )


__all__ = [
    "build_airy_problem",
    "build_coda_problem",
    "build_narrative_emitter",
    "build_pfp_controller",
    "build_symbol_game_controller",
    "build_symbol_game_engine",
    "build_turn_driver_controller",
    "create_default_demo_runner",
    "create_default_event_bus",
    "create_default_gate_evaluator",
    "create_default_outbox",
    "create_default_pfp_provider",
    "create_default_pfp_solver",
    "create_default_pfp_storage",
    "create_default_pipeline_runner",
    "create_file_turn_driver_journal",
]
