"""
--- yaml
title: courage
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/courage/__init__.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Thin Python Adapter for omega_core (Rust). Provides the Python-side
  surface for the Omega scanner, prompt geometry perception, sovereign
  bridge, categorical routing, prompt genealogy tracking, and reactor
  integration. When anomalon_core (Rust via PyO3) is available, most
  computation delegates to Rust; otherwise Python fallbacks are used.
content_hash: 1148842ed2d5212421a45350f0d5eb170d2b24bad1e9ae0a002d973aeff5232a
version: 3
---
"""
from __future__ import annotations

from .bridges.bindings import publish_event, scan, scan_legacy, scan_rust

__all__ = [
    "publish_event",
    "scan",
    "scan_legacy",
    "scan_rust",
]
