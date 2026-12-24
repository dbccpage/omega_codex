"""
Engine Library - Infrastructure for pipeline engines.

DEPRECATION NOTICE (Phase 4 Kernel Crystallization):
    Legacy engines in service_lib/engines/ are deprecated.
    Use backend/engines/ for Engine subclasses (ADR-034-001).

    Migrated:
        - ClaimsEngine -> backend.engines.claims.ClaimsEngine
        - EmbeddingEngine -> backend.engines.embedding.EmbeddingEngine

This library provides INFRASTRUCTURE only:
    - Base classes: Engine, StatusMachine, RetryPolicy
    - Events: SprintEvent, InMemoryEventStore, PgEventStore
    - Gates: Re-exports from anomalon_kernel.application.gates
    - Orchestration: MultiEngineAgent

For new engines, extend backend.engines.service_base.Engine (not service_lib.service_base.Engine).
"""

import warnings

from anomalon_kernel.application.services.service_lib.service_base.engine import Engine
from anomalon_kernel.application.services.service_lib.service_base.retry_policy import RetryPolicy, exponential_backoff
from anomalon_kernel.application.services.service_lib.service_base.status_machine import Status, StatusMachine

# Deprecated: Legacy engines still exported for backward compatibility
# TODO: Remove after migration complete
# from anomalon_kernel.application.services.service_lib.components import (
#     MaintenanceEngine,
#     ScraperEngine,
#     SeederEngine,
#     TextExtractorEngine,
# )

# Re-export migrated engines from their new locations
try:
    from anomalon_kernel.application.services.claims import ClaimsEngine
except ImportError:
    from anomalon_kernel.application.services.service_lib.components import ClaimsEngine

from anomalon_kernel.application.services.service_lib.orchestrator import (
    EngineConfig,
    EngineMetrics,
    EngineState,
    MultiEngineAgent,
    ScalingDecision,
)


def __getattr__(name: str):
    """Emit deprecation warnings for legacy engine imports."""
    deprecated_engines = {
        "ClaimsEngine": "backend.engines.claims.ClaimsEngine",
        "EmbeddingEngine": "backend.engines.embedding.EmbeddingEngine",
    }
    if name in deprecated_engines:
        warnings.warn(
            f"{name} is deprecated. Use {deprecated_engines[name]} instead.",
            DeprecationWarning,
            stacklevel=2,
        )
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")

__all__ = [
    # Base classes (infrastructure)
    "Engine",
    "RetryPolicy",
    "Status",
    "StatusMachine",
    "exponential_backoff",
    # Orchestration (infrastructure)
    "EngineConfig",
    "EngineMetrics",
    "EngineState",
    "MultiEngineAgent",
    "ScalingDecision",
    # Deprecated: Legacy engines (use backend.engines.* instead)
    "ClaimsEngine",
    # "MaintenanceEngine",
    # "ScraperEngine",
    # "SeederEngine",
    # "TextExtractorEngine",
]
