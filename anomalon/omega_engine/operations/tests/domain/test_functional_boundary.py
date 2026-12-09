# -*- coding: utf-8 -*-
"""Tests for operations functional boundary refusal domain invariants.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/domain/)
AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from anomalon.omega_engine.pfp.functional_boundary import (
    FUNCTIONAL_OWNER,
    REFUSAL_CODE,
    RustFunctionalRequired,
    require_rust_functional,
)


def test_functional_boundary_constants() -> None:
    """Refusal code and sovereign functional owner match domain invariant."""
    assert REFUSAL_CODE == "RUST_FUNCTIONAL_REQUIRED"
    assert FUNCTIONAL_OWNER == "omega_engine/crates_rs/omega_functional/src"


def test_rust_functional_required_exception_structure() -> None:
    """RustFunctionalRequired carries refusal code and points to the Rust crate owner."""
    exc = RustFunctionalRequired("operations/legacy_adapter")
    assert isinstance(exc, ValueError)
    assert exc.code == "RUST_FUNCTIONAL_REQUIRED"
    msg = str(exc)
    assert "RUST_FUNCTIONAL_REQUIRED" in msg
    assert "operations/legacy_adapter" in msg
    assert "omega_engine/crates_rs/omega_functional/src is the sole calculator" in msg
    assert "A Rust-backed adapter is required." in msg


def test_require_rust_functional_unconditionally_raises() -> None:
    """require_rust_functional halts execution with a typed RustFunctionalRequired refusal."""
    with pytest.raises(RustFunctionalRequired) as exc_info:
        require_rust_functional("test_caller")

    assert exc_info.value.code == REFUSAL_CODE
    assert "test_caller" in str(exc_info.value)
