"""Agent schema system with inheritable domain models.

This module provides:
- JSON Schema files for validation
- Python dataclasses for type safety
- Jinja2 templates for dynamic generation
- Schema inheritance for role-specific extensions

Schema Version: 5.0
"""

from sdlc.agents.schemas.models import (
    AgentType,
    BaseMetrics,
    CouncilMetrics,
    DeveloperMetrics,
    EnforcerMetrics,
    EpistemicState,
    FrankfurtAlignment,
    Outcome,
    SMEMetrics,
    Timing,
    WorkMetrics,
    create_metrics_for_role,
)

__all__ = [
    "AgentType",
    "BaseMetrics",
    "CouncilMetrics",
    "DeveloperMetrics",
    "EnforcerMetrics",
    "EpistemicState",
    "FrankfurtAlignment",
    "Outcome",
    "SMEMetrics",
    "Timing",
    "WorkMetrics",
    "create_metrics_for_role",
]
