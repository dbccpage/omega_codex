"""
--- yaml
title: retry_policy
file_name: retry_policy.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/service_base/retry_policy.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.service_base.retry_policy instead."""

from anomalon_kernel.infrastructure.service_components.service_base.retry_policy import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.service_base.retry_policy import (  # noqa: F401
    DEFAULT_RETRY_POLICY,
    RetryPolicy,
    exponential_backoff,
    linear_backoff,
)
