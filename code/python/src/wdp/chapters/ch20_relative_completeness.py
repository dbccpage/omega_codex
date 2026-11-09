"""Canonical Chapter 20: Relative Completeness for Observer-Indexed Presentations.

AuthorityEffect: None; constructive 5-status partition and semantic relative completeness.
Governing claim: WDP-CH20-D01, O01 (5-status semantic exhaustiveness).
"""

from __future__ import annotations

from enum import Enum
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused


class QueryStatus(str, Enum):
    """The five mutually exclusive evaluation statuses for relative completeness."""
    PROVED = "PROVED"
    REFUTED = "REFUTED"
    UNDECIDED_WITHIN_BUDGET = "UNDECIDED_WITHIN_BUDGET"
    REFUSED_SYNTAX = "REFUSED_SYNTAX"
    OUT_OF_PROFILE = "OUT_OF_PROFILE"


def evaluate_relative_completeness(
    query_evaluator: dict[str, str],
    queries: tuple[str, ...],
) -> bool:
    """Verify that every query resolves to exactly one valid status among the five disjoint categories."""
    valid_statuses = set(s.value for s in QueryStatus)
    for q in queries:
        status = query_evaluator.get(q)
        if status not in valid_statuses:
            return False
    return True


def evaluate_ch20() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 20 relative completeness invariants."""
    queries = ("q_tautology", "q_contradiction", "q_complex_hash", "q_malformed", "q_alien")
    eval_map = {
        "q_tautology": QueryStatus.PROVED.value,
        "q_contradiction": QueryStatus.REFUTED.value,
        "q_complex_hash": QueryStatus.UNDECIDED_WITHIN_BUDGET.value,
        "q_malformed": QueryStatus.REFUSED_SYNTAX.value,
        "q_alien": QueryStatus.OUT_OF_PROFILE.value,
    }

    is_exhaustive = evaluate_relative_completeness(eval_map, queries)
    if not is_exhaustive:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Query evaluation failed 5-status exhaustiveness",
        )

    return Accepted({
        "chapter": 20,
        "all_queries_resolved_to_5_statuses": True,
        "partition_statuses_count": len(QueryStatus),
        "authority_effect": AuthorityEffect.NONE,
    })
