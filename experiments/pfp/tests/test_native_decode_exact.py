"""Retained native JSON decodes without floats. AuthorityEffect: None."""

from __future__ import annotations

import pytest
from adversary.domain.native_gate_check import decode_native_json


def test_integers_and_text_decode_unchanged() -> None:
    assert decode_native_json('{"a": 1, "b": "0.5", "c": [2, -3]}') == {"a": 1, "b": "0.5", "c": [2, -3]}


@pytest.mark.parametrize("token", ["0.5", "1e2", "1.0", "-0.0"])
def test_a_non_integer_token_is_refused(token: str) -> None:
    with pytest.raises(ValueError, match="NATIVE_GATE_RAW_NON_INTEGER"):
        decode_native_json(f'{{"x": {token}}}')


def test_duplicate_keys_and_constants_stay_refused() -> None:
    with pytest.raises(ValueError, match="NATIVE_GATE_RAW_DUPLICATE_KEY"):
        decode_native_json('{"a": 1, "a": 2}')
    with pytest.raises(ValueError):
        decode_native_json('{"a": NaN}')
