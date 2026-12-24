"""
Shared SDLC Infrastructure Components

Provides reusable components for orchestration:
- StateMachine: Generic state machine for phase management
- PhaseExecutor: Base class for phase execution
- MetricsCollector: Base metrics collection and reporting
- PhaseConfig/PhaseResult: Common data structures
"""

from anomalon_kernel.application.services.sdlc.shared.metrics_base import (
    MetricsCollector,
    OrchestratorMetrics,
    PhaseMetrics,
)
from anomalon_kernel.application.services.sdlc.shared.phase_executor import (
    PhaseConfig,
    PhaseExecutor,
    PhaseResult,
    PhaseStatus,
)
from anomalon_kernel.application.services.sdlc.shared.state_machine import (
    InvalidStateError,
    InvalidTransitionError,
    StateMachine,
    StateTransition,
)

__all__ = [
    # State machine
    "StateMachine",
    "StateTransition",
    "InvalidStateError",
    "InvalidTransitionError",
    # Phase execution
    "PhaseConfig",
    "PhaseResult",
    "PhaseStatus",
    "PhaseExecutor",
    # Metrics
    "MetricsCollector",
    "PhaseMetrics",
    "OrchestratorMetrics",
]
