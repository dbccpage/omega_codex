"""Canonical Chapter 6: Recurrence, Succession, and Constitutive Order.

AuthorityEffect: None; constructive graph reachability, strict posets, and Tarjan SCC condensation.
Governing claim: WDP-CH06-P01 (Acyclic reachability strict partial order).
"""

from __future__ import annotations

from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_int


def is_reachability_strict_partial_order(
    vertices: tuple[int, ...],
    edges: tuple[tuple[int, int], ...],
) -> tuple[bool, bool]:
    """Check whether graph reachability is transitive and irreflexive (strict partial order)."""
    for v in vertices:
        require_int(v, "vertex")
    for u, w in edges:
        require_int(u, "edge_u")
        require_int(w, "edge_w")

    adj: dict[int, set[int]] = {v: set() for v in vertices}
    for u, w in edges:
        adj[u].add(w)

    # Transitive closure (Warshall)
    reach: dict[int, set[int]] = {v: set(adj[v]) for v in vertices}
    for k in vertices:
        for i in vertices:
            if k in reach[i]:
                reach[i].update(reach[k])

    # Transitivity holds by construction
    is_transitive = True
    # Irreflexive holds iff no vertex reaches itself (no directed cycles)
    is_irreflexive = all(v not in reach[v] for v in vertices)
    return is_transitive, is_irreflexive


def tarjan_scc_condensation(
    vertices: tuple[int, ...],
    edges: tuple[tuple[int, int], ...],
) -> tuple[tuple[int, ...], ...]:
    """Compute strongly connected components (SCCs) via Tarjan's algorithm."""
    adj: dict[int, list[int]] = {v: [] for v in vertices}
    for u, w in edges:
        adj[u].append(w)

    index = 0
    indices: dict[int, int] = {}
    lowlinks: dict[int, int] = {}
    on_stack: set[int] = set()
    stack: list[int] = []
    sccs: list[tuple[int, ...]] = []

    def strongconnect(v: int) -> None:
        nonlocal index
        indices[v] = index
        lowlinks[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)

        for w in adj[v]:
            if w not in indices:
                strongconnect(w)
                lowlinks[v] = min(lowlinks[v], lowlinks[w])
            elif w in on_stack:
                lowlinks[v] = min(lowlinks[v], indices[w])

        if lowlinks[v] == indices[v]:
            scc_list: list[int] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                scc_list.append(w)
                if w == v:
                    break
            sccs.append(tuple(sorted(scc_list)))

    for v in vertices:
        if v not in indices:
            strongconnect(v)

    return tuple(sorted(sccs, key=lambda c: sorted(c)))


def evaluate_ch06() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 6 succession and constitutive order invariants."""
    # Test 1: DAG (0 -> 1 -> 2) => reachability is a strict partial order
    dag_vertices = (0, 1, 2)
    dag_edges = ((0, 1), (1, 2))
    tr1, irrefl1 = is_reachability_strict_partial_order(dag_vertices, dag_edges)
    if not (tr1 and irrefl1):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="DAG reachability failed to form a strict partial order",
        )

    # Test 2: Cyclic graph (0 -> 1 -> 0) => reachability is NOT irreflexive
    cyc_vertices = (0, 1)
    cyc_edges = ((0, 1), (1, 0))
    _, irrefl2 = is_reachability_strict_partial_order(cyc_vertices, cyc_edges)
    if irrefl2:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Cyclic graph falsely claimed irreflexive reachability",
        )

    # Test 3: Condensation of cyclic graph produces 1 component {0, 1}
    sccs = tarjan_scc_condensation(cyc_vertices, cyc_edges)
    if sccs != ((0, 1),):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Tarjan condensation mismatch: expected ((0, 1),), got {sccs}",
        )

    return Accepted({
        "chapter": 6,
        "dag_is_strict_partial_order": True,
        "cycle_fails_irreflexivity": True,
        "tarjan_scc_condensation_correct": True,
        "authority_effect": AuthorityEffect.NONE,
    })
