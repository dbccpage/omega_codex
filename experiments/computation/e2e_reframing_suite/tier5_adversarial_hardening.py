"""Mutate fields of the on-disk replay receipt and require the specific diagnostic."""

from __future__ import annotations

from collections.abc import Callable
from copy import deepcopy
from typing import Any

from .e2e_common import (
    E2EContext,
    E2EFailure,
    TestSpec,
    extract_certificates_summary,
    extract_der193_bridge_summary,
    extract_hadamard_ccz_bridge_summary,
    load_committed_receipt_json,
    parse_json_strict_no_floats,
    require,
    validate_verdict_and_family_consistency,
    verify_fi08_evidence,
)


def _mutated_field(
    test_id: str, feature: str, title: str, path: tuple[str | int, ...],
    replacement: Any, checker: Callable[[E2EContext, dict[str, Any]], Any],
    diagnostic: str,
) -> TestSpec:
    def check(ctx: E2EContext) -> dict[str, Any]:
        original, _ = load_committed_receipt_json(ctx)
        checker(ctx, original)
        altered = deepcopy(original)
        node = altered
        for key in path[:-1]:
            node = node[key]
        require(node[path[-1]] != replacement, f"{test_id}: edit has no effect")
        node[path[-1]] = replacement
        try:
            checker(ctx, altered)
        except E2EFailure as exc:
            require(diagnostic in str(exc), f"{test_id}: unrelated failure: {exc}")
            return {"field": list(path), "diagnostic": str(exc)}
        raise E2EFailure(f"{test_id}: corrupted field accepted")

    return TestSpec(test_id, 5, (feature,), title, (), check)


def _duplicate_field(ctx: E2EContext) -> dict[str, Any]:
    _, raw = load_committed_receipt_json(ctx)
    opening = raw.index(b"{")
    forged = raw[:opening + 1] + b'"abs_failure_count": 0,' + raw[opening + 1:]
    try:
        parse_json_strict_no_floats(forged)
    except ValueError as exc:
        require(str(exc) == "Duplicate JSON field 'abs_failure_count'", f"Unexpected JSON failure: {exc}")
        return {"rejected_field": "abs_failure_count"}
    raise E2EFailure("Duplicate count accepted")


def build_tier5_specs() -> tuple[TestSpec, ...]:
    return (
        TestSpec("T5-01", 5, ("FI-04",), "Duplicate receipt count", (), _duplicate_field),
        _mutated_field("T5-02", "FI-10", "Forged operation saving on a tie",
                       ("winning_family", "instances", 0, "unsplit", "min_ops_any_tree"),
                       287310850, lambda _, obj: validate_verdict_and_family_consistency(obj),
                       "strict signed_ops"),
        _mutated_field("T5-03", "FI-08", "Branch list disagrees with its recorded sum",
                       ("surrounding_network", "k2_coupled", "branch_scalars", 0),
                       0, verify_fi08_evidence, "branch_scalars branch sum"),
        _mutated_field("T5-04", "FI-13", "Changed raw model count with unused variables",
                       ("der193_bridge", "all_occur", "models_raw"),
                       7, lambda _, obj: extract_der193_bridge_summary(obj), "models_full == 28"),
        _mutated_field("T5-05", "FI-13", "Changed imaginary component of cubic amplitude",
                       ("hadamard_ccz_bridge", "x012", "amplitude_000_im"),
                       1, lambda _, obj: extract_hadamard_ccz_bridge_summary(obj), "imaginary amplitude"),
        _mutated_field("T5-06", "FI-12", "Changed semantic certificate branch value",
                       ("certificates", "saving_cert", "semantic_cert", "branch_evals", 0, "scalar"),
                       0, lambda _, obj: extract_certificates_summary(obj), "semantic_cert branch sum"),
    )
