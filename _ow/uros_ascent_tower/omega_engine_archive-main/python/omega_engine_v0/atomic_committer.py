"""
--- yaml
title: atomic_committer
file_name: atomic_committer.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/atomic_committer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""DEPRECATED: Import from anomalon_kernel.infrastructure.service_components.atomic_committer instead."""

from anomalon_kernel.infrastructure.service_components.atomic_committer import *  # noqa: F401,F403
from anomalon_kernel.infrastructure.service_components.atomic_committer import (  # noqa: F401
    AtomicCommitter,
    ILogger,
    commit,
)
