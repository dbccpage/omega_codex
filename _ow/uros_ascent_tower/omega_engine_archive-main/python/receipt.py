"""Retrieval receipt.

Reports what happened, measured. It does NOT report a single unqualified
recall figure: the previous `rho` was computed from candidates selected BEFORE
the read loop, so it could report `rho=1.0` alongside an empty payload
(reproduced 2026-07-28). A frontier statement cannot lie that way, because every
number below is a count of something that actually happened.
"""

from __future__ import annotations

from typing import Any, Dict, List

# The licensed alphabet this tool emits (a SUBSET of OE-005 s13 + OE-006 Def 007C.10).
# It does not implement the full 18; it never invents a code outside them.
STOP_DISCOVERY_OK = "DISCOVERY_OK"
STOP_UNREACHABLE_LOCUS = "UNREACHABLE_LOCUS"
STOP_CONTEXT_BUDGET_EXCEEDED = "CONTEXT_BUDGET_EXCEEDED"
STOP_STALE_INDEX = "STALE_INDEX"
STOP_ROUTE_INVALID = "ROUTE_INVALID"
STOP_RECEIPT_INVALID = "RECEIPT_INVALID"
STOP_MANIFEST_PARSE_ERROR = "MANIFEST_PARSE_ERROR"
STOP_SCHEMA_INVALID = "SCHEMA_INVALID"
STOP_INDEX_MISSING = "INDEX_MISSING"

LICENSED = frozenset(
    {
        STOP_DISCOVERY_OK,
        STOP_UNREACHABLE_LOCUS,
        STOP_CONTEXT_BUDGET_EXCEEDED,
        STOP_STALE_INDEX,
        STOP_ROUTE_INVALID,
        STOP_RECEIPT_INVALID,
        STOP_MANIFEST_PARSE_ERROR,
        STOP_SCHEMA_INVALID,
        STOP_INDEX_MISSING,
    }
)


def build(
    estate: str,
    estate_root: str,
    snapshot: str,
    query_tokens: List[str],
    disc: Dict[str, Any],
    frontier_n: int,
    delivered: List[Dict[str, Any]],
    refused: List[Dict[str, str]],
    stale: List[str],
    budget_tokens: int,
    tokens_loaded: int,
    depth: int,
) -> Dict[str, Any]:
    return {
        "estate": estate,
        "estate_root": estate_root,
        "index_snapshot": snapshot,
        "query_tokens": query_tokens,
        "descent_path": disc["path"],
        "page_costs": disc["page_costs"],
        "node_digests": disc["node_digests"],
        "reached_leaves": disc["leaves"],
        # MEASURED. Not a claimed bound -- the previous receipt asserted
        # depth*max(b,m), a single-path formula a multi-node frontier violates.
        "pages_opened": disc["pages_opened"],
        "descent_cost_entries": sum(disc["page_costs"]),
        "descent_truncated_by": disc["truncated_by"],
        # Frontier statement, in place of an unqualified recall figure.
        "frontier_loci": frontier_n,
        "delivered_loci": len(delivered),
        "refused_loci": refused,
        "stale_loci": stale,
        "budget_tokens": budget_tokens,
        "tokens_loaded": tokens_loaded,
        "depth": depth,
        "note": (
            "frontier_loci is what the opaque descent reached; delivered_loci is what "
            "fit the budget. Neither is a relevance judgement -- this tool does not "
            "rank or score. Relevance is the caller's decision."
        ),
    }
