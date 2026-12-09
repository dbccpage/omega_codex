"""Unit tests for Railway-Oriented Programming (ROP) domain primitives.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    sequence,
    traverse,
)


def test_ok_properties_and_methods():
    ok = Ok(10)
    assert ok.is_ok is True
    assert ok.is_err is False
    assert ok.unwrap() == 10
    with pytest.raises(ValueError, match="cannot unwrap_err"):
        ok.unwrap_err()
    assert ok.map(lambda x: x * 2) == Ok(20)
    assert ok.map_error(lambda e: f"err:{e}") == Ok(10)
    assert ok.bind(lambda x: Ok(str(x))) == Ok("10")
    assert ok.and_then(lambda x: Ok(str(x))) == Ok("10")
    assert ok.recover(lambda e: Ok(0)) == Ok(10)


def test_err_properties_and_methods():
    err = Err("failed")
    assert err.is_ok is False
    assert err.is_err is True
    assert err.unwrap_err() == "failed"
    with pytest.raises(ValueError, match="cannot unwrap Err"):
        err.unwrap()
    assert err.map(lambda x: x * 2) == Err("failed")
    assert err.map_error(lambda e: f"prefixed:{e}") == Err("prefixed:failed")
    assert err.bind(lambda x: Ok(100)) == Err("failed")
    assert err.and_then(lambda x: Ok(100)) == Err("failed")
    assert err.recover(lambda e: Ok(99)) == Ok(99)


def test_refusal_value_object():
    refusal = Refusal(
        code="INVALID_STATE",
        message="The entity state is invalid",
        locus="domain/entity.py:42",
        details=(("key1", "val1"), ("key2", "val2")),
    )
    assert refusal.code == "INVALID_STATE"
    assert refusal.message == "The entity state is invalid"
    assert refusal.locus == "domain/entity.py:42"
    assert refusal.details == (("key1", "val1"), ("key2", "val2"))
    d = refusal.to_dict()
    assert d["code"] == "INVALID_STATE"
    assert d["details"] == {"key1": "val1", "key2": "val2"}

    # Refusal validation
    with pytest.raises(ValueError, match="code must be a canonical identifier"):
        Refusal(code="invalid code with spaces", message="msg")

    with pytest.raises(ValueError, match="message must be a non-empty string"):
        Refusal(code="CODE", message="   ")


def test_sequence_and_traverse():
    # Sequence success
    results: list[Result[int, str]] = [Ok(1), Ok(2), Ok(3)]
    seq = sequence(results)
    assert seq == Ok((1, 2, 3))

    # Sequence error
    results_err: list[Result[int, str]] = [Ok(1), Err("stop"), Ok(3)]
    assert sequence(results_err) == Err("stop")

    # Traverse success
    trav = traverse([1, 2, 3], lambda x: Ok(x * 10))
    assert trav == Ok((10, 20, 30))

    # Traverse error
    trav_err = traverse([1, 2, 3], lambda x: Err(f"bad_{x}") if x == 2 else Ok(x))
    assert trav_err == Err("bad_2")
