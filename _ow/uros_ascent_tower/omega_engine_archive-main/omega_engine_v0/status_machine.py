"""
--- yaml
title: status_machine
file_name: status_machine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/service_base/status_machine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.service_base.status_machine instead."""

from anomalon_kernel.infrastructure.service_components.service_base.status_machine import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.service_base.status_machine import (  # noqa: F401
    Status,
    StatusMachine,
    StatusTransition,
)
