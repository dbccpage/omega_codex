"""
--- yaml
title: multi_engine_agent
file_name: multi_engine_agent.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/orchestrator/multi_engine_agent.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.orchestrator.multi_engine_agent instead."""

from anomalon_kernel.infrastructure.service_components.orchestrator.multi_engine_agent import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.orchestrator.multi_engine_agent import (  # noqa: F401
    EngineConfig,
    EngineMetrics,
    EngineState,
    MultiEngineAgent,
    ScalingDecision,
)
