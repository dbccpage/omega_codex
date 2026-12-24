"""Tests for the KleisliRouter — Tier 1 routing engine."""
from __future__ import annotations

from typing import Any, Dict

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.kleisli_router import (
    KleisliRouter,
    RouterMonad,
    RouterState,
)
from anomalon_kernel.domain.invariants.latches.jester_latches import run_jester_suite
from anomalon_kernel.domain.invariants.latches.monkey_latches import run_monkey_suite


class TestKleisliRouterBasic:
    """Basic router operations."""

    def test_route_happy_path(self, monkey_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            default_fuel=64,
            log_budget=16_384,
            routes={"MONKEY": monkey_arrow},
            latch_suites={"MONKEY": run_monkey_suite},
            ledger=ledger,
        )
        result = router.route({"task": "MONKEY"}, context={})
        assert result.ok
        assert result.proofs["MONKEY_LOCAL_ONLY"] == "pass"
        assert result.proofs["MONKEY_PATCH_COUNT"] == "pass"
        assert result.proofs["LAMBDA_RANGE"] == "pass"
        assert result.witness_hash  # non-empty

    def test_route_unknown_task(self) -> None:
        router = KleisliRouter.bootstrap(routes={})
        result = router.route({"task": "NONEXISTENT"})
        assert not result.ok

    def test_route_jester_happy(self, jester_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"JESTER": jester_arrow},
            latch_suites={"JESTER": run_jester_suite},
            ledger=ledger,
        )
        result = router.route({"task": "JESTER"})
        assert result.ok
        assert result.proofs["JESTER_SCHEMA"] == "pass"
        assert result.proofs["ALLOWED_TAGS"] == "pass"

    def test_registry_is_sealed(self, monkey_arrow) -> None:
        router = KleisliRouter.bootstrap(routes={"MONKEY": monkey_arrow})
        assert router.has_task("MONKEY")
        assert not router.has_task("UNKNOWN")
        assert "MONKEY" in router.task_types


class TestKleisliRouterFailures:
    """Router must hard-stop on constraint violations."""

    def test_monkey_bad_scope_fails(self) -> None:
        """Global scope patches must fail MONKEY_LOCAL_ONLY."""

        def bad_monkey(req: Any) -> RouterMonad[Dict[str, Any]]:
            patches = [
                {"type": "edit", "scope": "global", "lambda_id": 10}
            ]
            st = RouterState(
                context=RouterState.freeze_context({}),
                fuel=8,
                log_budget=10000,
            )
            return RouterMonad.pure({"patches": patches}, st)

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"MONKEY": bad_monkey},
            latch_suites={"MONKEY": run_monkey_suite},
            ledger=ledger,
        )
        result = router.route({"task": "MONKEY"})
        assert not result.ok
        assert result.proofs.get("MONKEY_LOCAL_ONLY") == "fail"

    def test_jester_bad_tags_fails(self) -> None:
        """Invalid tags must fail ALLOWED_TAGS."""

        def bad_jester(req: Any) -> RouterMonad[Dict[str, Any]]:
            obj = {"report": {"summary": "ok"}, "tags": ["evil_tag"]}
            st = RouterState(
                context=RouterState.freeze_context({}),
                fuel=8,
                log_budget=10000,
            )
            return RouterMonad.pure(obj, st)

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"JESTER": bad_jester},
            latch_suites={"JESTER": run_jester_suite},
            ledger=ledger,
        )
        result = router.route({"task": "JESTER"})
        assert not result.ok
        assert result.proofs.get("ALLOWED_TAGS") == "fail"

    def test_monkey_empty_patches_fails(self) -> None:
        """Empty patch list must fail (R12 anti-vacuity)."""

        def empty_monkey(req: Any) -> RouterMonad[Dict[str, Any]]:
            st = RouterState(
                context=RouterState.freeze_context({}),
                fuel=8,
                log_budget=10000,
            )
            return RouterMonad.pure({"patches": []}, st)

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"MONKEY": empty_monkey},
            latch_suites={"MONKEY": run_monkey_suite},
            ledger=ledger,
        )
        result = router.route({"task": "MONKEY"})
        assert not result.ok


class TestRouterMultiTask:
    """Multiple task types in one router."""

    def test_monkey_and_jester_together(
        self, monkey_arrow, jester_arrow
    ) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"MONKEY": monkey_arrow, "JESTER": jester_arrow},
            latch_suites={
                "MONKEY": run_monkey_suite,
                "JESTER": run_jester_suite,
            },
            ledger=ledger,
        )
        r1 = router.route({"task": "MONKEY"})
        r2 = router.route({"task": "JESTER"})
        assert r1.ok
        assert r2.ok
