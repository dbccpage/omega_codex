"""Separate cost fields for a candidate consolidation.

Costs are the declared per-unit prices below. A missing proof body does
not become a proof-cost of zero, and a smaller statement tree is not
proof compression.
"""
from __future__ import annotations

import hashlib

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


def _positive_int(value):
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def _certificate_refusal(item, relation):
    """Refuse a certificate that is not a checked payload for ``relation``."""
    if not isinstance(item, dict):
        return "bogus-certificate"
    if item.get("stale") is True:
        return "stale-certificate"
    axioms = item.get("axioms") or []
    if any("sorryAx" in str(axiom) for axiom in axioms):
        return "sorryAx"
    if item.get("relation") != relation:
        return "unrelated-certificate"
    if item.get("replay") == "failed-rfl":
        return "failed-rfl"
    payload = item.get("payload")
    digest = item.get("digest")
    if not isinstance(payload, str) or not isinstance(digest, str):
        return "bogus-certificate"
    actual = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    if actual != digest:
        return "bogus-certificate"
    # A self-supplied digest proves byte integrity, not replay provenance.
    return "replay-evidence-unbound"


def compression_account(*, source_bytes, expressions, statements, proofs,
                        certificates, relation, statements_before=None,
                        collection_cost=None, generator_cost=None,
                        substitution_cost=None, adapter_cost=None,
                        residual_cost=None, replay_cost=None):
    """Report one account. ``kolmogorov_claimed`` stays false.

    ``proofs is None`` means the bodies were not extracted, so proof
    savings stay unmeasured. A bare string is not a certificate. A
    numeric consolidation ratio is ``collection / (generator +
    substitutions + adapters + certificate + residual)`` and is reported
    only when each of those costs is a positive integer on a checked
    certificate. This entry point has no authenticated replay binding and
    therefore cannot promote a self-hashed payload. ``replay_cost`` is recorded separately and is not folded
    into that ratio.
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
        refusals = [_certificate_refusal(item, relation) for item in certificates]
        refusal = next((item for item in refusals if item), None)
        if refusal is not None:
            consolidation = None
            consolidation_ratio = "unmeasured"
            consolidation_status = refusal
            certificate_cost = None
        else:
            certificate_cost = sum(
                len(item["payload"].encode("utf-8")) * costs["certificate_byte"]
                for item in certificates)
            parts = (collection_cost, generator_cost, substitution_cost,
                     adapter_cost, residual_cost)
            if (certificate_cost and all(_positive_int(part) for part in parts)):
                denominator = (generator_cost + substitution_cost + adapter_cost
                               + certificate_cost + residual_cost)
                consolidation_ratio = collection_cost / denominator
            else:
                consolidation_ratio = "unmeasured"
            consolidation = {
                "certificate_cost": certificate_cost,
                "statement_cost": statement_cost,
                "relation": relation,
                "collection_cost": collection_cost,
                "generator_cost": generator_cost,
                "substitution_cost": substitution_cost,
                "adapter_cost": adapter_cost,
                "residual_cost": residual_cost,
            }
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
        "collection_cost": collection_cost,
        "generator_cost": generator_cost,
        "substitution_cost": substitution_cost,
        "adapter_cost": adapter_cost,
        "residual_cost": residual_cost,
        "replay_cost": replay_cost,
        "kolmogorov_claimed": False,
    }
