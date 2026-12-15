"""
Thin entrypoint for Omega wiring: Meta-10 -> Meta-9 -> Adapter -> App.
Importing this module does not pull in application.services or backend.
Used by the wiring smoke test and by callers that need only solve_problem.
"""

from __future__ import annotations

import uuid
import structlog

_log = structlog.get_logger()


def solve_problem(problem_spec: dict):
    """
    Application entrypoint for an end-to-end problem run.
    Emits meta10.start then orchestrates Meta-10 -> Meta-9 -> adapter -> kernel.
    """
    trace_id = str(uuid.uuid4())
    step = 0
    _log.info(
        "meta10.start",
        trace_id=trace_id,
        step=step,
        caller="application",
        module=__name__,
        function="solve_problem",
        problem_hash=hash(str(problem_spec)),
    )

    from anomalon_kernel.domain.rules.meta10_axioms import Meta10Axioms

    m10 = Meta10Axioms()
    step = 1
    constraints = m10.evaluate(problem_spec, trace_id=trace_id, step=step)

    from anomalon_kernel.domain.rules.meta9_rules import Meta9Rules

    m9 = Meta9Rules()
    step = 2
    ruleset = m9.choose_pipeline(constraints, trace_id=trace_id, step=step)

    from anomalon_kernel.omega_py.bindings import scan

    step = 3
    res = scan(ruleset.materialize(problem_spec), trace_id=trace_id, step=step)

    return consume_result(res, trace_id, step=9)


def consume_result(result: object, trace_id: str, step: int):
    _log.info(
        "app.consume",
        trace_id=trace_id,
        step=step,
        module=__name__,
        function="consume_result",
        verdict=getattr(result, "verdict", None),
        next_action="render",
    )
    return result
