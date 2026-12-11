"""The OEWAS solver-plan frontier adapter fails closed.

Plan-frontier selection belongs to the Rust omega_solvers::solver_of_solvers;
the Python solver_of_solvers and higher-operad kernel are retired (f4c6fcf3).
Every entry point refuses with RUNTIME_RETIRED and names the Rust owner.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    compile_workflow,
    execute_evaluate_and_replay_candidate,
    residual_evaluator_digest,
    route_replayed_finite_grammar,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    SOLVER_SUCCESSOR,
    assert_runtime_retired,
)


def test_residual_evaluator_digest_refuses_and_names_the_rust_owner() -> None:
    refusal = assert_runtime_retired(
        residual_evaluator_digest(None), "solver_frontier", mentions=SOLVER_SUCCESSOR
    )
    assert "solver_of_solvers" in refusal.message


def test_candidate_execution_refuses_as_runtime_retired() -> None:
    result = execute_evaluate_and_replay_candidate(None, None, {}, None, None, None, None)
    assert_runtime_retired(result, "solver_frontier", mentions=SOLVER_SUCCESSOR)


def test_frontier_routing_refuses_as_runtime_retired() -> None:
    result = route_replayed_finite_grammar(None, None, (), None, None, None, None)
    assert_runtime_retired(result, "solver_frontier", mentions=SOLVER_SUCCESSOR)


def test_plan_compilation_for_candidates_refuses_too() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )
