"""
--- yaml
title: invariant_semiring
file_name: invariant_semiring.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/invariant_semiring.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Re-export from domain. Canonical: anomalon_kernel.domain.primitives.invariant_semiring."""

from anomalon_kernel.domain.primitives.invariant_semiring import Score

__all__ = ["Score"]
