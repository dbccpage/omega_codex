"""
--- yaml
title: resilient_api
file_name: resilient_api.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/resilient_api.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.resilient_api instead."""

from anomalon_kernel.infrastructure.service_components.resilient_api import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.resilient_api import (  # noqa: F401
    record_api_error,
    resilient_call,
)
