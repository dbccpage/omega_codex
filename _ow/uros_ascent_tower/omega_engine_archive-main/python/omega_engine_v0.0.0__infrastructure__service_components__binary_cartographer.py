"""
--- yaml
title: binary_cartographer
file_name: binary_cartographer.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/binary_cartographer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

BinaryCartographer: bit-perfect identity hash of state via canonical bytes + SHA-3.

Sprint 139 – STORY-139-005. Single entry point for Event Spine / Diamond Press identity.
"""

from __future__ import annotations

import hashlib
from typing import Any

from anomalon_kernel.infrastructure.service_components.strict_float_canonicalizer import StrictFloatCanonicalizer


def identity_hash(state_data: dict[str, Any]) -> str:
    """Return SHA-3 (256) hex digest of canonical bytes for state.

    Identity is over StrictFloatCanonicalizer.pack(state_data); same logical
    state with different float representations (NaN, -0.0) yields the same hash.
    """
    canonical_bytes = StrictFloatCanonicalizer.pack(state_data)
    return hashlib.sha3_256(canonical_bytes).hexdigest()


class BinaryCartographer:
    """Single entry point for bit-perfect state identity (canonicalize then SHA-3)."""

    @classmethod
    def identity_hash(cls, state_data: dict[str, Any]) -> str:
        """Same as module-level identity_hash(); identity over canonical bytes."""
        return identity_hash(state_data)
