"""LawSuite — Monad law proofs for RouterMonad.

Tests the three Kleisli monad laws:
    1. Left identity:   pure(a).bind(f) ≡ f(a)
    2. Right identity:  m.bind(pure) ≡ m
    3. Associativity:   m.bind(f).bind(g) ≡ m.bind(λa. f(a).bind(g))
"""
from __future__ import annotations

from typing import Any

import pytest

from anomalon_kernel.domain.invariants.kleisli_router import (
    RouterMonad,
    RouterState,
)


def _make_state(fuel: int = 50) -> RouterState:
    return RouterState(
        context=RouterState.freeze_context({}),
        fuel=fuel,
        log_budget=10000,
    )


def _arrow_add_ten(x: Any) -> RouterMonad[int]:
    """Arrow: x → x + 10."""
    return RouterMonad.pure(
        int(x) + 10 if isinstance(x, (int, float)) else 10,
        _make_state(),
    )


def _arrow_double(x: Any) -> RouterMonad[int]:
    """Arrow: x → x * 2."""
    return RouterMonad.pure(
        int(x) * 2 if isinstance(x, (int, float)) else 0,
        _make_state(),
    )


def _arrow_negate(x: Any) -> RouterMonad[int]:
    """Arrow: x → -x."""
    return RouterMonad.pure(
        -int(x) if isinstance(x, (int, float)) else 0,
        _make_state(),
    )


class TestMonadLaws:
    """RouterMonad must satisfy the three Kleisli monad laws."""

    @pytest.mark.parametrize(
        "value,arrow",
        [
            (5, _arrow_add_ten),
            (0, _arrow_double),
            (7, _arrow_negate),
            (100, _arrow_add_ten),
            (-3, _arrow_double),
        ],
    )
    def test_left_identity(self, value: int, arrow) -> None:
        """pure(a).bind(f) ≡ f(a) — value equivalence."""
        state = _make_state()
        lhs = RouterMonad.pure(value, state).bind(arrow)
        rhs = arrow(value)
        assert lhs.value == rhs.value
        assert lhs.ok == rhs.ok

    @pytest.mark.parametrize("value", [1, 42, -7, 0, 999])
    def test_right_identity(self, value: int) -> None:
        """m.bind(pure) ≡ m — value equivalence."""
        state = _make_state()
        m = RouterMonad.pure(value, state)

        def pure_wrap(x: Any) -> RouterMonad[Any]:
            return RouterMonad.pure(x, _make_state())

        result = m.bind(pure_wrap)
        assert result.value == m.value
        assert result.ok == m.ok

    @pytest.mark.parametrize(
        "value,f,g",
        [
            (5, _arrow_add_ten, _arrow_double),
            (3, _arrow_double, _arrow_negate),
            (10, _arrow_negate, _arrow_add_ten),
            (0, _arrow_add_ten, _arrow_negate),
            (7, _arrow_double, _arrow_add_ten),
        ],
    )
    def test_associativity(self, value: int, f, g) -> None:
        """m.bind(f).bind(g) ≡ m.bind(λa. f(a).bind(g)) — value equiv."""
        state = _make_state()
        m = RouterMonad.pure(value, state)

        lhs = m.bind(f).bind(g)
        rhs = m.bind(lambda a, _f=f, _g=g: _f(a).bind(_g))

        assert lhs.value == rhs.value
        assert lhs.ok == rhs.ok


class TestMonadErrorPropagation:
    """Error monad behavior: short-circuit on failure."""

    def test_bind_on_failed_monad_short_circuits(self) -> None:
        from anomalon_kernel.domain.invariants.errors import LoopExhausted

        state = _make_state()
        err = LoopExhausted(
            code="TEST", message="test", fuel_consumed=0
        )
        m = RouterMonad.fail(err, state)
        result = m.bind(_arrow_add_ten)
        assert not result.ok
        # Value is None (from the fail factory)
        assert result.value is None

    def test_bind_at_zero_fuel_returns_loop_exhausted(self) -> None:
        state = _make_state(fuel=0)
        m = RouterMonad.pure(5, state)
        result = m.bind(_arrow_add_ten)
        assert not result.ok
        assert any(
            e.code == "LOOP_EXHAUSTED" for e in result.state.errors
        )


class TestFuelConsumption:
    """Fuel must strictly decrease on each bind."""

    def test_fuel_decreases(self) -> None:
        state = _make_state(fuel=10)
        m = RouterMonad.pure(5, state)
        result = m.bind(_arrow_add_ten)
        assert result.state.fuel < state.fuel

    def test_chain_of_three_consumes_three(self) -> None:
        """Each bind consumes 1 fuel: 10 → 9 → 8 → 7 after 3 binds."""
        state = _make_state(fuel=10)
        m = RouterMonad.pure(1, state)
        r = m.bind(_arrow_add_ten).bind(_arrow_double).bind(_arrow_negate)
        assert r.ok
        # bind uses caller's fuel minus FUEL_DELTA each step:
        # 10 → 9 → 8 → 7
        assert r.state.fuel == 7, (
            f"Expected fuel=7 after 3 binds from 10, got {r.state.fuel}"
        )

    def test_exhaustion_at_exact_limit(self) -> None:
        """fuel=1 allows exactly 1 bind, then the second bind exhausts."""
        state = _make_state(fuel=1)
        m = RouterMonad.pure(5, state)
        r1 = m.bind(_arrow_add_ten)
        assert r1.ok, "First bind must succeed (fuel was 1 > 0)"
        assert r1.state.fuel == 0, "Fuel should be 0 after single bind"
        # Second bind sees fuel=0 and must produce LoopExhausted
        r2 = r1.bind(_arrow_double)
        assert not r2.ok, "Second bind must fail — fuel is 0"
        assert any(
            e.code == "LOOP_EXHAUSTED" for e in r2.state.errors
        ), "Expected LOOP_EXHAUSTED error after fuel depletion"
