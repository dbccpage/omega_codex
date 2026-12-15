"""
--- yaml
title: strict_float_canonicalizer
file_name: strict_float_canonicalizer.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/strict_float_canonicalizer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

StrictFloatCanonicalizer: bit-perfect float normalization for BinaryCartographer.

Tier 0 Invariant: Floating-point determinism across platforms.
Normalizes NaN to a single canonical bit pattern and -0.0 to +0.0 before MsgPack
serialization so hashes are reproducible (e.g. SHA-3) regardless of CPU/compiler.

Note: NaN is encoded as raw bytes (_CANONICAL_NAN_BYTES). A state that contains
that exact bytes value in a non-float context would hash the same as a NaN;
if type distinctions must be preserved, use a tagged encoding (e.g. msgpack
ExtType) in a future revision.

Sprint 139 – STORY-139-001.
"""

from __future__ import annotations

import math
import struct
from typing import Any

import msgpack

# Canonical NaN bit pattern (IEEE 754 quiet NaN, same across platforms)
_CANONICAL_NAN_BYTES: bytes = struct.pack(">Q", 0x7FF8_0000_0000_0000)


def _canonicalize_value(value: Any) -> Any:
    """Recursively canonicalize floats in a value; leave other types unchanged."""
    if isinstance(value, float):
        if math.isnan(value):
            return _CANONICAL_NAN_BYTES
        if value == 0.0:
            return 0.0
        return value
    if isinstance(value, dict):
        return {k: _canonicalize_value(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_canonicalize_value(v) for v in value]
    return value


def _sorted_for_pack(value: Any) -> Any:
    """Return a copy with all dict keys sorted for deterministic msgpack output."""
    if isinstance(value, dict):
        return {k: _sorted_for_pack(v) for k, v in sorted(value.items())}
    if isinstance(value, (list, tuple)):
        return [_sorted_for_pack(v) for v in value]
    return value


def pack(state_data: dict[str, Any]) -> bytes:
    """Produce deterministic bytes from a state dict with normalized floats.

    - All NaN variants become a single canonical byte sequence.
    - -0.0 is normalized to +0.0.
    - Dict keys are sorted for deterministic ordering.
    """
    clean = _canonicalize_value(state_data)
    ordered = _sorted_for_pack(clean)
    return msgpack.packb(ordered, use_bin_type=True)


class StrictFloatCanonicalizer:
    """Tier 0 Invariant: floating-point determinism for bit-perfect hashing."""

    CANONICAL_NAN_BYTES: bytes = _CANONICAL_NAN_BYTES

    @staticmethod
    def _canonicalize_value(value: Any) -> Any:
        """Recursively canonicalize floats; return value suitable for msgpack."""
        return _canonicalize_value(value)

    @classmethod
    def pack(cls, state_data: dict[str, Any]) -> bytes:
        """Produce deterministic bytes from state dict (NaN and signed zero normalized)."""
        return pack(state_data)
