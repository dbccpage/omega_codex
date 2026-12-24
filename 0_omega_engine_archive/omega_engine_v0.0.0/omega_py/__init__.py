"""
--- yaml
title: omega_py
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/omega_py/__init__.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: Thin Python Adapter for omega_core (Rust).
---
"""
from .bindings import publish_event, scan

__all__ = ["scan", "publish_event"]
