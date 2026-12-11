from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from typing import Any

from omega_engine_prompt_civilization.domain.causal_witness import (
    SealedCausalWitness,
    is_sealed_digest,
)


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode('utf-8')


def verify_causal_witness(witness: Any, *, expected_dataset_sha256: str | None = None) -> bool:
    """Verify a ``SealedCausalWitness`` and optional binding to ``expected_dataset_sha256``."""
    if not isinstance(witness, SealedCausalWitness):
        return False
    if not is_sealed_digest(witness.receipt_sha256):
        return False
    expected = 'sha256:' + hashlib.sha256(witness.canonical_body.encode('utf-8')).hexdigest()
    if witness.receipt_sha256 != expected:
        return False
    if expected_dataset_sha256 is not None:
        try:
            body = json.loads(witness.canonical_body)
        except json.JSONDecodeError:
            return False
        if not isinstance(body, dict) or body.get('dataset_sha256') != expected_dataset_sha256:
            return False
    return True


def _require_exact_int(value: Any, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f'{name} must be an exact int, got {type(value).__name__}')
    return value


def _require_exact_fraction(value: Any, name: str) -> Fraction:
    if isinstance(value, (bool, float)):
        raise TypeError(f'ZERO_FLOAT_LAW: {name} must be Fraction, int, or str, got {type(value).__name__}')
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    raise TypeError(f'{name} must be convertible to exact Fraction')


