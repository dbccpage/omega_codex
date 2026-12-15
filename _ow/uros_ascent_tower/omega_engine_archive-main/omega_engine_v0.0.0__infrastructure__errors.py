"""
--- yaml
title: errors
file_name: errors.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/errors.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Re-export from domain. Canonical: anomalon_kernel.domain.kernel_errors."""

from anomalon_kernel.domain.kernel_errors import (
    DatabaseUnavailableError,
    ErrorCategory,
    ErrorCode,
    KernelError,
    StructuralDissonance,
)

__all__ = [
    "DatabaseUnavailableError",
    "ErrorCategory",
    "ErrorCode",
    "KernelError",
    "StructuralDissonance",
]
