"""Unified Engines Package.

Contains all engines complying with ADR-034-001 (Unified Engine Architecture).

Sprint 103: Base Engine
Sprint 104: Engine Migration
Sprint 105: Claims & Embedding Engines
Sprint 118: DevelopmentEngine (Sprint Workflow Orchestration)
Sprint 119: DiamondPressEngine (Layer 11 -- Diamond Press)
Sprint 120: SymmetryBreakingEngine (Hilbert-space hallucination detector)
Sprint 121-0: CognitionDefender
Sprint 125: SentinelEngine (Heartbeat verification via compression ratio)
Sprint 127: TaskRouterEngine Tier 0 + LocalInferenceEngine generate()
Sprint 133: Semiotic Arbitrage Scanner (TrendScanner, ArbitrageTrigger,
            MarketingLoop, KillSwitch, SASOrchestrator)
"""

from anomalon_kernel.application.services.service_base import (
    Engine,
    EngineInput,
    EngineNotFoundError,
    EngineOutput,
    EngineRegistry,
)
from anomalon_kernel.application.services.claims import ClaimsEngine
from anomalon_kernel.application.services.claims_judge import ClaimsJudge
from anomalon_kernel.application.services.diamond_press import DiamondPressEngine
from anomalon_kernel.application.services.embedding import EmbeddingEngine
from anomalon_kernel.application.services.pipeline_base import (
    PhaseReceipt,
    PipelineConfig,
    PipelineEngine,
    PipelinePhase,
    PipelineResult,
)

try:
    from anomalon_kernel.application.services.feed_manager import FeedManager
except ImportError:  # feedparser not installed (optional)
    FeedManager = None  # type: ignore[misc, assignment]
from anomalon_kernel.domain.education.models import StudentState

from anomalon_kernel.application.services.lesson_planner import (
    LessonPlanner,
    load_atoms_from_basis,
    load_basis_manifest,
    load_manifold,
)
from anomalon_kernel.application.services.local_inference import LocalInferenceEngine
from anomalon_kernel.application.services.marketing import (
    ArbitrageTriggerEngine,
    KillSwitchEngine,
    MarketingLoopEngine,
    SASOrchestrator,
    TrendScannerEngine,
)
from anomalon_kernel.application.services.scrape_worker import ScrapeWorker
from anomalon_kernel.application.services.sentinel_service.heartbeat import SentinelEngine
from anomalon_kernel.application.services.task_router import TaskRouterEngine
from anomalon_kernel.application.services.text_processor import TextProcessor

# Lazy imports to break circular dependency:
#   services/__init__ → cognition_defender → omega_py.sbe → services.service_lib → services/__init__
def __getattr__(name: str):
    if name == "CognitionDefender":
        from anomalon_kernel.application.services.cognition_defender import CognitionDefender
        return CognitionDefender
    if name == "SymmetryBreakingEngine":
        from anomalon_kernel.omega_py.sbe import SymmetryBreakingEngine
        return SymmetryBreakingEngine
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
from anomalon_kernel.application.services.warfare_context import WarEngine

try:
    from anomalon_kernel.application.services.sdlc.development.engine import DevelopmentEngine
except ImportError:  # pragma: no cover - optional dependency
    DevelopmentEngine = None

__all__ = [
    # Core
    "Engine",
    "EngineInput",
    "EngineOutput",
    "EngineRegistry",
    "EngineNotFoundError",
    # Pipeline ABC
    "PipelineConfig",
    "PipelineEngine",
    "PipelinePhase",
    "PipelineResult",
    "PhaseReceipt",
    # Implementations
    "ArbitrageTriggerEngine",
    "ClaimsEngine",
    "ClaimsJudge",
    "CognitionDefender",
    "FeedManager",
    "ScrapeWorker",
    "TextProcessor",
    "DevelopmentEngine",
    "DiamondPressEngine",
    "EmbeddingEngine",
    "KillSwitchEngine",
    "LocalInferenceEngine",
    "MarketingLoopEngine",
    "SASOrchestrator",
    "SentinelEngine",
    "LessonPlanner",
    "StudentState",
    "load_atoms_from_basis",
    "load_basis_manifest",
    "load_manifold",
    "SymmetryBreakingEngine",
    "TaskRouterEngine",
    "TrendScannerEngine",
    "WarEngine",
]
