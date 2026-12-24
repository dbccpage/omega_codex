"""
--- yaml
title: Application Layer Adapters
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/application/adapters/
status: Crystallized
invariance_level: Tier 1 (Application)
logic_system: Category Theory / Adjunction
substrate: Python
---

Application-layer adapters for bridging domain primitives into application context.

This package contains adapters that lift domain-level categorical structures
(Morph, Profunctor) into the application layer, enabling composition with
application engines and services.

Key adapters:
    - CLAdjunction: Categorical adjunction adapter for Morph/Profunctor lifting
"""

from anomalon_kernel.application.adapters.cl_adjunction import (
    ApplicationContext,
    CLAdjunction,
)

__all__ = [
    "ApplicationContext",
    "CLAdjunction",
]
