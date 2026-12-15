"""
--- yaml
title: test_quality_gate
file_name: test_quality_gate.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/gates/test_quality_gate.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Re-export from anomalon_kernel.application.gates (canonical)."""

from anomalon_kernel.application.gates.test_quality_gate import (
    TestQualityGate,
    TestQualityResult,
    WeakAssertionPattern,
    enforce_quality_gate,
)

__all__ = ["TestQualityGate", "TestQualityResult", "WeakAssertionPattern", "enforce_quality_gate"]
