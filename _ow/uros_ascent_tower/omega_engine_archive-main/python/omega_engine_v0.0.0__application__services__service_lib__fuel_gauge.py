"""
--- yaml
title: fuel_gauge
file_name: fuel_gauge.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/fuel_gauge.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.fuel_gauge instead."""

from anomalon_kernel.infrastructure.service_components.fuel_gauge import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.fuel_gauge import (  # noqa: F401
    ApiProviderStatus,
    FuelGaugeResult,
    LocalStatus,
    OllamaModelStatus,
    get_fuel_status,
    render_dashboard,
)
