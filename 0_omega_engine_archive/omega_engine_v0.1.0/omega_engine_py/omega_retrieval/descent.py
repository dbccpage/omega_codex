"""Opaque descent under a GLOBAL budget, returning a frontier.

STORY-001-001 -- no scoring, no ranking. `rank_candidates` and `score_candidate`
are in `forbidden_implementation_tokens` of every contract type in the corpus
(kernel, engine, search_kernel, diagnostic); `search_kernel.contract.yaml` also
lists `candidate_scoring` / `candidate_ranking` in `non_role` and requires tests
named `search_does_not_rank_candidates` / `search_does_not_score_candidate`.

So this module decides only ONE thing: which pages to open, by opaque Bloom
membership. What comes back is the reached FRONTIER. The caller judges relevance.

STORY-001-005 -- the budget is GLOBAL over the whole descent. Applying `k` at
every node let the frontier multiply per level (measured: 8 leaves at depth 4
with k=2), which is neither bounded nor what a leaf-cover cardinality means.
"""

from __future__ import annotations

from typing import Any, Dict, List

DEFAULT_MAX_LEAVES = 8
DEFAULT_MAX_PAGES = 64


def descend(
    tree: Dict[str, Any],
    query_tokens: List[str],
    max_leaves: int = DEFAULT_MAX_LEAVES,
    max_pages: int = DEFAULT_MAX_PAGES,
) -> Dict[str, Any]:
    """Breadth-first opaque descent. Returns the reached frontier + measured cost.

    Budget semantics: `max_leaves` caps the frontier across the WHOLE descent,
    not per node. `max_pages` caps pages opened. Exceeding either is reported as
    a truncation, never a silently wider sweep.
    """
    if max_leaves < 1:
        raise ValueError(f"max_leaves must be >= 1 (got {max_leaves})")
    if max_pages < 1:
        raise ValueError(f"max_pages must be >= 1 (got {max_pages})")

    nodes = tree["nodes"]
    root = tree.get("root")
    empty = {
        "path": [],
        "page_costs": [],
        "node_digests": [],
        "leaves": [],
        "pages_opened": 0,
        "truncated_by": None,
    }
    if not root:
        return empty

    from .tree import bloom_has

    path: List[str] = []
    page_costs: List[int] = []
    node_digests: List[str] = []
    leaves: List[str] = []
    seen: set = set()
    truncated_by = None

    frontier = [root]
    while frontier:
        nxt: List[str] = []
        for nid in frontier:
            if nid in seen:
                continue
            if len(path) >= max_pages:
                truncated_by = "max_pages"
                break
            seen.add(nid)
            node = nodes[nid]
            path.append(nid)
            page_costs.append(node["page_cost"])
            node_digests.append(node["digest"])

            if node.get("leaf"):
                if len(leaves) >= max_leaves:
                    truncated_by = truncated_by or "max_leaves"
                    continue
                leaves.append(nid)
                continue

            # Opaque routing: follow children whose Bloom admits ANY query token.
            # No score is computed and no ordering by relevance is applied; the
            # children keep their structural order.
            for cid in node["children"]:
                bits = int(nodes[cid]["bloom"], 16)
                if any(bloom_has(bits, t) for t in query_tokens):
                    nxt.append(cid)
        if truncated_by == "max_pages":
            break
        frontier = nxt

    return {
        "path": path,
        "page_costs": page_costs,
        "node_digests": node_digests,
        "leaves": leaves,
        "pages_opened": len(path),
        "truncated_by": truncated_by,
    }


def frontier_loci(tree: Dict[str, Any], leaves: List[str]) -> List[Dict[str, Any]]:
    """Loci in the reached leaves, in deterministic SEMANTIC-FREE order (by uri).

    Deliberately not ordered by relevance: that would be candidate ranking.
    """
    out: List[Dict[str, Any]] = []
    for lid in leaves:
        out.extend(tree["nodes"][lid]["support"])
    out.sort(key=lambda s: s["uri"])
    return out
