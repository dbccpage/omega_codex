"""Separate cost fields for a candidate consolidation.

Costs are the declared per-unit prices below. A missing proof body does
not become a proof-cost of zero, and a smaller statement tree is not
proof compression.
"""
from __future__ import annotations

from .ir import CHILD_POS

DECLARED_ENCODING_COSTS = {
    "source_byte": 1,
    "expression_node": 1,
    "statement_node": 1,
    "proof_node": 1,
    "certificate_byte": 1,
}

VERIFIED_CONSOLIDATION_RELATIONS = frozenset({
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
})


def node_count(tree) -> int:
    if not isinstance(tree, list) or not tree:
        return 0
    total = 1
    for index in CHILD_POS.get(tree[0], ()):
        if index < len(tree):
            total += node_count(tree[index])
    return total


def _nodes(trees):
    if trees is None:
        return None
    return sum(node_count(tree) for tree in trees)


def compression_account(*, source_bytes, expressions, statements, proofs,
                        certificates, relation, statements_before=None):
    """Report one account. ``kolmogorov_claimed`` stays false.

    ``proofs is None`` means the bodies were not extracted.
    ``certificates is None`` or empty means the consolidation ratio is
    unmeasured. A shared statement schema is not verified consolidation.
    """
    costs = dict(DECLARED_ENCODING_COSTS)
    source_cost = None if source_bytes is None else (
        source_bytes * costs["source_byte"])
    expression_nodes = _nodes(expressions)
    statement_nodes = _nodes(statements)
    statement_nodes_before = _nodes(statements_before)
    statement_cost = None if statement_nodes is None else (
        statement_nodes * costs["statement_node"])
    statement_cost_before = None if statement_nodes_before is None else (
        statement_nodes_before * costs["statement_node"])
    if proofs is None:
        proof_nodes = None
        proof_cost = None
    else:
        proof_nodes = _nodes(proofs)
        proof_cost = proof_nodes * costs["proof_node"]
    # A cost is not a compression ratio. This function has no before/after
    # proof-body pair, so the ratio stays unmeasured.
    proof_compression = "unmeasured"
    if relation not in VERIFIED_CONSOLIDATION_RELATIONS:
        consolidation = None
        consolidation_ratio = None
        consolidation_status = "not-verified-mathematical-consolidation"
        certificate_cost = None
    elif not certificates:
        consolidation = None
        consolidation_ratio = "unmeasured"
        consolidation_status = "certificates-absent"
        certificate_cost = None
    else:
        certificate_cost = sum(
            len(item.encode("utf-8")) * costs["certificate_byte"]
            for item in certificates)
        consolidation = {
            "certificate_cost": certificate_cost,
            "statement_cost": statement_cost,
            "relation": relation,
        }
        if statement_cost:
            consolidation_ratio = certificate_cost / statement_cost
        else:
            consolidation_ratio = "unmeasured"
        consolidation_status = "verified-relation"
    return {
        "source_bytes": source_bytes,
        "source_cost": source_cost,
        "expression_nodes": expression_nodes,
        "statement_nodes": statement_nodes,
        "statement_cost": statement_cost,
        "statement_nodes_before": statement_nodes_before,
        "statement_cost_before": statement_cost_before,
        "proof_nodes": proof_nodes,
        "proof_cost": proof_cost,
        "proof_compression": proof_compression,
        "verified_mathematical_consolidation": consolidation,
        "consolidation_ratio": consolidation_ratio,
        "consolidation_status": consolidation_status,
        "certificate_cost": certificate_cost,
        "encoding_costs": costs,
        "relation": relation,
        "kolmogorov_claimed": False,
    }
