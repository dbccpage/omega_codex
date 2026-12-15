"""
--- yaml
title: engine
file_name: engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/service_base/engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.service_base.engine instead."""

from anomalon_kernel.infrastructure.service_components.service_base.engine import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.service_base.engine import Engine, EngineConfig  # noqa: F401
