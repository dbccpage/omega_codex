"""
--- yaml
title: hardened_lambdas
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/__init__.py
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Package init for the hardened_lambdas engine collection. This is the canonical
  location for all Diamond Press verified Python code. The loader infrastructure
  lives in anomalon_kernel/infrastructure/lambda_loader/.
---

Hardened Lambdas — Diamond Press Output Directory
=================================================

This package contains all verified mathematical computation functions that form
the Omega Engine's sovereign computation substrate. Files in this directory have
passed the Diamond Press 4-phase audit:

  1. Energy Audit (Jester)
  2. Constructive Proof (Green)
  3. Embodiment Check (Blue)
  4. Diamond Hardening (Master)

Organization:
  - bounty_*.py    — Research bounty solutions
  - qm_*.py        — Quantum mechanics modules
  - qft_*.py       — Quantum field theory modules
  - condensed_*.py — Condensed matter physics
  - category/      — Category theory (migrated from domain/invariants/)
  - physics/       — Physics calculations (migrated from domain/rules/)
  - meta/          — Meta-level governance (migrated from domain/rules/)
  - latches/       — Latch mechanisms (migrated from domain/invariants/)

Usage:
    from anomalon_kernel.infrastructure.lambda_loader import load_lambda, load_lambda_by_path

    # Load by content hash (secure)
    fn = load_lambda("abc123...")
    result = fn(param=value)

    # Load by path (for development)
    from pathlib import Path
    fn = load_lambda_by_path(Path("path/to/lambda.py"))
"""

from __future__ import annotations

# Re-export the loader for convenience
from anomalon_kernel.infrastructure.lambda_loader import (
    load_lambda,
    load_lambda_by_path,
    cache_size,
    clear_cache,
    LambdaEntrypoint,
    LAMBDA_DIR,
    ALLOWED_LAMBDA_PREFIXES,
)

__all__ = [
    "load_lambda",
    "load_lambda_by_path",
    "cache_size",
    "clear_cache",
    "LambdaEntrypoint",
    "LAMBDA_DIR",
    "ALLOWED_LAMBDA_PREFIXES",
]
