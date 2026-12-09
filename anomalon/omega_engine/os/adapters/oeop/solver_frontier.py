"""Retired: OEOS execution/replay adapter for the finite solver-plan frontier.

It selected a cost frontier through the Python `omega_engine/kernel/
solver_of_solvers` and replayed candidates over the Python higher-operad
kernel; both were retired in f4c6fcf3. Plan-frontier selection is owned by the
Rust `omega_solvers::solver_of_solvers` in `omega_engine/crates_rs/
omega_solvers`, which has no Python seam yet. Under
RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a typed
`RUNTIME_RETIRED` refusal (see `..kernel_retirement`); nothing is executed,
evaluated, replayed or routed. The implementation remains in git history
before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from anomalon.omega_engine.operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "anomalon.omega_engine.os.adapters.oeop.solver_frontier"
SOLVER_FRONTIER_RETIRED_MESSAGE = (
    "the Python solver_of_solvers and higher-operad kernel are retired; "
    "plan-frontier selection is owned by omega_engine/crates_rs/omega_solvers "
    "(solver_of_solvers), which has no Python seam yet"
)


def _retired() -> Result[Any, Refusal]:
    return kernel_retired(_LOCUS, SOLVER_FRONTIER_RETIRED_MESSAGE)


def residual_evaluator_digest(evaluator: Any) -> Result[Any, Refusal]:
    del evaluator
    return _retired()


def execute_evaluate_and_replay_candidate(
    candidate: Any,
    plan: Any,
    operands: Mapping[str, Any],
    policy: Any,
    evaluators: Any,
    store: Any,
    context: Any,
) -> Result[Any, Refusal]:
    del candidate, plan, operands, policy, evaluators, store, context
    return _retired()


def route_replayed_finite_grammar(
    declaration: Any,
    grammar: Any,
    runs: tuple[Any, ...],
    policy: Any,
    evaluators: Any,
    store: Any,
    context: Any,
    equivalence_paths: tuple[Any, ...] = (),
) -> Result[Any, Refusal]:
    del declaration, grammar, runs, policy, evaluators, store, context, equivalence_paths
    return _retired()


__all__ = [
    "SOLVER_FRONTIER_RETIRED_MESSAGE",
    "execute_evaluate_and_replay_candidate",
    "residual_evaluator_digest",
    "route_replayed_finite_grammar",
]
