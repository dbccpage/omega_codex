"""Shard-tree construction over an estate snapshot.

Per-node Bloom filters give a bounded page and, crucially, a SEMANTICALLY OPAQUE
routing test: a set-membership probe understands nothing about meaning. That is
what `search_kernel.contract.yaml` licenses ("explores or orders proposals using
opaque traversal rules"), and it is why this module contains no scoring.
"""

from __future__ import annotations

import hashlib
from typing import Any, Dict, List, Tuple

from . import digest as _digest

DEFAULT_BRANCH = 8
DEFAULT_LEAF = 16
BLOOM_BITS = 1024
BLOOM_HASHES = 3


class TreeParamError(ValueError):
    """Typed refusal for degenerate tree parameters."""


def _bloom_bits(token: str) -> List[int]:
    # Bloom positions only -- not a content digest. Kept local and cheap on
    # purpose; content digests come from omega_hashes (see digest.py).
    return [
        int(hashlib.sha256(f"{i}:{token}".encode("utf-8")).hexdigest(), 16) % BLOOM_BITS
        for i in range(BLOOM_HASHES)
    ]


def bloom_add(bits: int, tokens: List[str]) -> int:
    for tok in tokens:
        for pos in _bloom_bits(tok):
            bits |= 1 << pos
    return bits


def bloom_has(bits: int, token: str) -> bool:
    return all((bits >> pos) & 1 for pos in _bloom_bits(token))


def _sort_key(loc: Dict[str, Any]) -> Tuple[str, str]:
    f = loc["facets"]
    return (f[0] if f else "~", loc["uri"])


def build_shard_tree(
    loci: List[Dict[str, Any]], branch: int = DEFAULT_BRANCH, leaf: int = DEFAULT_LEAF
) -> Dict[str, Any]:
    """Bottom-up covering tree with bounded pages.

    branch must be >= 2: branch=1 cannot reduce a level and loops forever;
    branch=0 raises inside range(). Both were live crashes/hangs before.
    """
    if branch < 2:
        raise TreeParamError(
            f"branch must be >= 2 (got {branch}); branch=1 never terminates"
        )
    if leaf < 1:
        raise TreeParamError(f"leaf capacity must be >= 1 (got {leaf})")

    loci = sorted(loci, key=_sort_key)
    nodes: List[Dict[str, Any]] = []
    for i in range(0, len(loci), leaf):
        chunk = loci[i : i + leaf]
        bloom = 0
        for lc in chunk:
            # FULL facets: truncating here made a locus routable-but-invisible.
            bloom = bloom_add(bloom, lc["facets"])
        support = [
            {
                "uri": lc["uri"],
                "title": lc["title"],
                "kind": lc["kind"],
                "content_digest": lc["content_digest"],
                "lines": lc["lines"],
            }
            for lc in chunk
        ]
        node = {
            "id": f"L{len(nodes)}",
            "leaf": True,
            "bloom": format(bloom, "x"),
            "support": support,
            "support_n": len(chunk),
            "page_cost": len(chunk),
            "digest": _digest.leaf_digest(
                [(lc["uri"], lc["content_digest"]) for lc in chunk]
            ),
        }
        nodes.append(node)

    if not nodes:
        return {"root": None, "n": 0, "depth": 0, "nodes": {}}

    table: Dict[str, Dict[str, Any]] = {n["id"]: n for n in nodes}
    level, depth, ctr = nodes, 1, 0
    while len(level) > 1:
        parents: List[Dict[str, Any]] = []
        for i in range(0, len(level), branch):
            kids = level[i : i + branch]
            bloom = 0
            for k in kids:
                bloom |= int(k["bloom"], 16)
            node = {
                "id": f"N{ctr}",
                "leaf": False,
                "bloom": format(bloom, "x"),
                "children": [k["id"] for k in kids],
                "page_cost": len(kids),
                "digest": _digest.node_digest([k["digest"] for k in kids]),
            }
            table[node["id"]] = node
            parents.append(node)
            ctr += 1
        level = parents
        depth += 1

    return {"root": level[0]["id"], "n": len(loci), "depth": depth, "nodes": table}


def structural_checks(tree: Dict[str, Any], branch: int, leaf: int) -> Dict[str, Any]:
    """Structural invariants only -- NOT a Def 007C.1 verification.

    Evaluating Def 007C.1 requires J = (P_index, c, m) and its TWO-SIDED page-cost
    bound c <= w_index(v) <= P_index. This tool carries neither P_index nor c, so
    it does not claim to evaluate the definition.
    """
    nodes = tree["nodes"]
    leaves = [n for n in nodes.values() if n.get("leaf")]
    covered = {s["uri"] for n in leaves for s in n["support"]}
    child_refs: Dict[str, int] = {}
    dangling: List[str] = []
    for n in nodes.values():
        for c in n.get("children", []):
            child_refs[c] = child_refs.get(c, 0) + 1
            if c not in nodes:
                dangling.append(c)
    root = tree.get("root")
    return {
        "root_defined": bool(root) and root in nodes,
        "union_coverage": len(covered) == tree["n"],
        "leaf_capacity_respected": max((n["support_n"] for n in leaves), default=0)
        <= leaf,
        "fanout_respected": max(
            (n["page_cost"] for n in nodes.values() if not n.get("leaf")), default=0
        )
        <= branch,
        "no_dangling_children": not dangling,
        "single_parent": all(v <= 1 for v in child_refs.values()),
        "def_007c1_evaluated": False,
        "def_007c1_note": (
            "Def 007C.1 needs J = (P_index, c, m) and a two-sided page-cost bound; "
            "this tool carries neither P_index nor c, so it is NOT evaluated."
        ),
        "metrics": {"n": tree["n"], "depth": tree["depth"], "leaves": len(leaves)},
    }
