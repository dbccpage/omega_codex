"""
--- yaml
title: strict_float_canonicalizer
file_name: strict_float_canonicalizer.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/strict_float_canonicalizer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.strict_float_canonicalizer instead."""

from anomalon_kernel.infrastructure.service_components.strict_float_canonicalizer import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.strict_float_canonicalizer import (  # noqa: F401
    StrictFloatCanonicalizer,
    pack,
)
