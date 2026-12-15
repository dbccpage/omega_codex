"""Router integration tests — all four press-path arrows."""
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
from anomalon_kernel.domain.invariants.latches.sentinel_latches import run_sentinel_suite
from anomalon_kernel.domain.invariants.latches.symmetry_latches import run_symmetry_suite


def _make_state() -> RouterState:
    return RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )


class TestSentinelRouterIntegration:
    """Router with Sentinel arrow."""

    def test_sentinel_happy(self, sentinel_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"SENTINEL": sentinel_arrow},
            latch_suites={"SENTINEL": run_sentinel_suite},
            ledger=ledger,
        )
        result = router.route({"task": "SENTINEL"})
        assert result.ok
        assert result.proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "pass"

    def test_sentinel_mutable_global_fails(self) -> None:
        def bad_sentinel(req: Any) -> RouterMonad[Dict[str, Any]]:
            return RouterMonad.pure(
                {"code": "state = []\n"}, _make_state()
            )

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"SENTINEL": bad_sentinel},
            latch_suites={"SENTINEL": run_sentinel_suite},
            ledger=ledger,
        )
        result = router.route({"task": "SENTINEL"})
        assert not result.ok
        assert result.proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "fail"


class TestARERouterIntegration:
    """Router with ARE/Symmetry arrow."""

    def test_are_happy(self, are_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"ARE": are_arrow},
            latch_suites={"ARE": run_symmetry_suite},
            ledger=ledger,
        )
        result = router.route({"task": "ARE"})
        assert result.ok
        assert result.proofs["MIN_SPECIMENS"] == "pass"
        assert result.proofs["EVIDENCE_REQUIRED"] == "pass"

    def test_are_insufficient_specimens_fails(self) -> None:
        def bad_are(req: Any) -> RouterMonad[Dict[str, Any]]:
            return RouterMonad.pure(
                {"specimen_count": 2, "evidence": []}, _make_state()
            )

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"ARE": bad_are},
            latch_suites={"ARE": run_symmetry_suite},
            ledger=ledger,
        )
        result = router.route({"task": "ARE"})
        assert not result.ok


class TestFullPressPath:
    """All four arrows registered and routed independently."""

    def test_all_four_pass(
        self, monkey_arrow, jester_arrow, sentinel_arrow, are_arrow
    ) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={
                "MONKEY": monkey_arrow,
                "JESTER": jester_arrow,
                "SENTINEL": sentinel_arrow,
                "ARE": are_arrow,
            },
            latch_suites={
                "MONKEY": run_monkey_suite,
                "JESTER": run_jester_suite,
                "SENTINEL": run_sentinel_suite,
                "ARE": run_symmetry_suite,
            },
            ledger=ledger,
        )
        for task in ("MONKEY", "JESTER", "SENTINEL", "ARE"):
            result = router.route({"task": task})
            assert result.ok, f"{task} failed: {result.state.errors}"
            assert result.witness_hash, f"{task} missing witness hash"

    def test_witness_hashes_differ_per_task(
        self, monkey_arrow, jester_arrow, sentinel_arrow, are_arrow
    ) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={
                "MONKEY": monkey_arrow,
                "JESTER": jester_arrow,
                "SENTINEL": sentinel_arrow,
                "ARE": are_arrow,
            },
            latch_suites={
                "MONKEY": run_monkey_suite,
                "JESTER": run_jester_suite,
                "SENTINEL": run_sentinel_suite,
                "ARE": run_symmetry_suite,
            },
            ledger=ledger,
        )
        hashes = set()
        for task in ("MONKEY", "JESTER", "SENTINEL", "ARE"):
            result = router.route({"task": task})
            hashes.add(result.witness_hash)
        assert len(hashes) == 4, "Each task must produce a unique witness hash"
