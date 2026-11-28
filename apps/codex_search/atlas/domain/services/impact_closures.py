"""Pure domain services for G3 separated closures (backward-support, forward-impact, artifact-reproduction)
and incremental vs full structural validation equivalence (T4).

AuthorityEffect: None.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any, Mapping, Sequence

DEDUCTIVE_KINDS = frozenset({"derives", "supplies_terms", "extends_to", "discharges"})


def _is_deductive_edge(edge: Mapping[str, Any]) -> bool:
    return bool(edge.get("is_deductive", False)) and str(edge.get("kind", "")) in DEDUCTIVE_KINDS


@dataclass(frozen=True)
class GraphPatchDelta:
    """Candidate incremental patch delta over a snapshot."""

    patch_id: str
    upsert_nodes: Mapping[str, Mapping[str, Any]]
    upsert_edges: Mapping[str, Mapping[str, Any]]
    remove_node_ids: frozenset[str] = frozenset()
    remove_edge_ids: frozenset[str] = frozenset()
    changed_artifact_paths: frozenset[str] = frozenset()


@dataclass(frozen=True)
class StructuralValidationReport:
    """Result of validating global deductive acyclicity, endpoint symmetry, and term supply."""

    valid: bool
    cycle_nodes: tuple[str, ...]
    asymmetric_edges: tuple[str, ...]
    unsupplied_term_nodes: dict[str, tuple[str, ...]]
    visited_artifact_count: int
    validated_node_count: int
    mode: str
    budget_exhausted_nodes: tuple[str, ...] = ()


def compute_backward_support_closure(
    *,
    target_ids: Sequence[str],
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
) -> tuple[frozenset[str], frozenset[str]]:
    """Compute backward deductive support closure (premises justifying target_ids)."""
    incoming: dict[str, list[tuple[str, str]]] = {}
    for eid, edge in edges.items():
        if not _is_deductive_edge(edge):
            continue
        frm = str(edge.get("from_id", ""))
        to = str(edge.get("to_id", ""))
        if frm and to:
            incoming.setdefault(to, []).append((eid, frm))

    visited_nodes: set[str] = set()
    visited_edges: set[str] = set()
    queue: deque[str] = deque(t for t in target_ids if t in nodes)
    while queue:
        cur = queue.popleft()
        if cur in visited_nodes:
            continue
        visited_nodes.add(cur)
        for eid, parent in sorted(incoming.get(cur, ())):
            visited_edges.add(eid)
            if parent in nodes and parent not in visited_nodes:
                queue.append(parent)
    return frozenset(visited_nodes), frozenset(visited_edges)


def compute_forward_impact_closure(
    *,
    changed_node_ids: Sequence[str],
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
    changed_terms: Sequence[str] = (),
) -> frozenset[str]:
    """Compute forward impact closure including distant consumers of changed term suppliers."""
    outgoing: dict[str, list[str]] = {}
    for edge in edges.values():
        frm = str(edge.get("from_id", ""))
        to = str(edge.get("to_id", ""))
        if frm and to:
            outgoing.setdefault(frm, []).append(to)

    affected_terms: set[str] = {str(t).strip() for t in changed_terms if str(t).strip()}
    seeds: set[str] = set()
    for cid in changed_node_ids:
        if cid in nodes:
            seeds.add(cid)
            for t in nodes[cid].get("defines_terms") or []:
                ts = str(t).strip()
                if ts:
                    affected_terms.add(ts)

    # Include any distant node holding or applying an affected term (outside immediate incoming cone)
    if affected_terms:
        for nid, node in nodes.items():
            holds = {str(t).strip() for t in (node.get("holds_on") or []) if str(t).strip()}
            if holds & affected_terms:
                seeds.add(nid)
        for edge in edges.values():
            applied = {str(t).strip() for t in (edge.get("terms_applied") or []) if str(t).strip()}
            if applied & affected_terms:
                to_id = str(edge.get("to_id", ""))
                if to_id in nodes:
                    seeds.add(to_id)

    impacted: set[str] = set()
    queue: deque[str] = deque(sorted(seeds))
    while queue:
        cur = queue.popleft()
        if cur in impacted:
            continue
        impacted.add(cur)
        for nxt in sorted(outgoing.get(cur, ())):
            if nxt in nodes and nxt not in impacted:
                queue.append(nxt)
    return frozenset(impacted)


def compute_artifact_reproduction_closure(
    *,
    changed_artifact_paths: Sequence[str],
    nodes: Mapping[str, Mapping[str, Any]],
) -> frozenset[str]:
    """Return ONLY the exact nodes whose bound artifact locators reference changed_artifact_paths."""
    changed_set = {str(p).strip().replace("\\", "/") for p in changed_artifact_paths if str(p).strip()}
    if not changed_set:
        return frozenset()
    affected: set[str] = set()
    for nid, node in nodes.items():
        for art in node.get("artifacts") or []:
            if not isinstance(art, dict):
                continue
            for field in ("path", "file", "receipt_path", "storage_key"):
                val = str(art.get(field, "")).strip().replace("\\", "/")
                if val and val in changed_set:
                    affected.add(nid)
                    break
    return frozenset(affected)


def _apply_delta_merged(
    base_nodes: Mapping[str, Mapping[str, Any]],
    base_edges: Mapping[str, Mapping[str, Any]],
    deltas: Sequence[GraphPatchDelta],
    *,
    merge_endpoints: bool = False,
) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    merged_nodes: dict[str, dict[str, Any]] = {k: dict(v) for k, v in base_nodes.items()}
    merged_edges: dict[str, dict[str, Any]] = {k: dict(v) for k, v in base_edges.items()}
    touched_by_multi: set[str] = set()
    seen_upserts: set[str] = set()
    for delta in deltas:
        for rn in delta.remove_node_ids:
            merged_nodes.pop(rn, None)
        for re_id in delta.remove_edge_ids:
            merged_edges.pop(re_id, None)
        for nid, ndata in delta.upsert_nodes.items():
            if nid in seen_upserts:
                touched_by_multi.add(nid)
            seen_upserts.add(nid)
            prev = merged_nodes.get(nid)
            next_n = dict(ndata)
            if merge_endpoints and prev is not None:
                prev_out = [str(x) for x in (prev.get("outgoing_edge_ids") or [])]
                next_out = [str(x) for x in (next_n.get("outgoing_edge_ids") or [])]
                prev_in = [str(x) for x in (prev.get("incoming_edge_ids") or [])]
                next_in = [str(x) for x in (next_n.get("incoming_edge_ids") or [])]
                next_n["outgoing_edge_ids"] = list(dict.fromkeys(prev_out + next_out))
                next_n["incoming_edge_ids"] = list(dict.fromkeys(prev_in + next_in))
            merged_nodes[nid] = next_n
        for eid, edata in delta.upsert_edges.items():
            merged_edges[eid] = dict(edata)
    if merge_endpoints and touched_by_multi:
        live_eids = set(merged_edges.keys())
        for nid in touched_by_multi:
            if nid in merged_nodes:
                merged_nodes[nid]["outgoing_edge_ids"] = [
                    e for e in merged_nodes[nid].get("outgoing_edge_ids") or [] if e in live_eids
                ]
                merged_nodes[nid]["incoming_edge_ids"] = [
                    e for e in merged_nodes[nid].get("incoming_edge_ids") or [] if e in live_eids
                ]
    return merged_nodes, merged_edges


def _check_asymmetric_edges(
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
) -> tuple[str, ...]:
    bad: list[str] = []
    for eid, edge in sorted(edges.items()):
        frm = str(edge.get("from_id", ""))
        to = str(edge.get("to_id", ""))
        if frm not in nodes or to not in nodes:
            bad.append(eid)
            continue
        out_ids = [str(x) for x in (nodes[frm].get("outgoing_edge_ids") or [])]
        in_ids = [str(x) for x in (nodes[to].get("incoming_edge_ids") or [])]
        if eid not in out_ids or eid not in in_ids:
            bad.append(eid)
    for nid, node in sorted(nodes.items()):
        for raw_eid in node.get("outgoing_edge_ids") or []:
            eid = str(raw_eid)
            edge = edges.get(eid)
            if edge is None or str(edge.get("from_id", "")) != nid:
                bad.append(eid)
        for raw_eid in node.get("incoming_edge_ids") or []:
            eid = str(raw_eid)
            edge = edges.get(eid)
            if edge is None or str(edge.get("to_id", "")) != nid:
                bad.append(eid)
    return tuple(sorted(set(bad)))


def _detect_deductive_cycle_nodes(
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
) -> tuple[str, ...]:
    indegree: dict[str, int] = {nid: 0 for nid in nodes}
    adj: dict[str, list[str]] = {nid: [] for nid in nodes}
    for edge in edges.values():
        if not _is_deductive_edge(edge):
            continue
        frm = str(edge.get("from_id", ""))
        to = str(edge.get("to_id", ""))
        if frm in nodes and to in nodes:
            adj[frm].append(to)
            indegree[to] += 1
    ready = sorted(nid for nid, deg in indegree.items() if deg == 0)
    ordered = 0
    while ready:
        cur = ready.pop(0)
        ordered += 1
        for nxt in sorted(adj[cur]):
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                ready.append(nxt)
    if ordered == len(nodes):
        return ()
    return tuple(sorted(nid for nid, deg in indegree.items() if deg > 0))


def _group_incoming_routes(edges: Sequence[Mapping[str, Any]]) -> list[list[Mapping[str, Any]]]:
    grouped: dict[str, list[Mapping[str, Any]]] = {}
    ungrouped: list[Mapping[str, Any]] = []
    for edge in edges:
        raw_groups = edge.get("premise_group_ids")
        if isinstance(raw_groups, list):
            clean_groups = [str(g).strip() for g in raw_groups if str(g).strip()]
        else:
            clean_groups = []
        if clean_groups:
            for gid in clean_groups:
                grouped.setdefault(gid, []).append(edge)
        else:
            ungrouped.append(edge)
    if not grouped:
        return [ungrouped] if ungrouped else []
    return [grouped[gid] + ungrouped for gid in sorted(grouped)]


def _bounded_product(
    choices: Sequence[Sequence[set[str]]],
    limit: int = 4096,
    *,
    relevant_terms: set[str] | None = None,
) -> tuple[list[tuple[set[str], ...]], bool]:
    total = 1
    for group in choices:
        total *= max(1, len(group))
    working_choices = choices
    if total > limit and relevant_terms is not None:
        pruned: list[list[set[str]]] = []
        for group in choices:
            seen_proj: dict[frozenset[str], set[str]] = {}
            for item in group:
                key = frozenset(item & relevant_terms)
                if key not in seen_proj:
                    seen_proj[key] = item
            pruned.append(list(seen_proj.values()))
        working_choices = pruned

    rows: list[tuple[set[str], ...]] = [()]
    truncated = False
    for group in working_choices:
        if not group:
            continue
        next_rows: list[tuple[set[str], ...]] = []
        for prefix in rows:
            for item in group:
                if len(next_rows) >= limit:
                    truncated = True
                    break
                next_rows.append(prefix + (item,))
            if truncated:
                break
        rows = next_rows
        if truncated:
            break
    return rows, truncated


def _check_term_supply(
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
    subset_ids: frozenset[str] | None = None,
) -> tuple[dict[str, tuple[str, ...]], tuple[str, ...]]:
    incoming: dict[str, list[Mapping[str, Any]]] = {nid: [] for nid in nodes}
    for edge in edges.values():
        if not _is_deductive_edge(edge):
            continue
        to = str(edge.get("to_id", ""))
        if to in incoming:
            incoming[to].append(edge)

    # Topological order for non-cyclic nodes
    indegree: dict[str, int] = {nid: 0 for nid in nodes}
    adj: dict[str, list[str]] = {nid: [] for nid in nodes}
    for edge in edges.values():
        if not _is_deductive_edge(edge):
            continue
        frm = str(edge.get("from_id", ""))
        to = str(edge.get("to_id", ""))
        if frm in nodes and to in nodes:
            adj[frm].append(to)
            indegree[to] += 1
    ready = sorted(nid for nid, deg in indegree.items() if deg == 0)
    topo: list[str] = []
    while ready:
        cur = ready.pop(0)
        topo.append(cur)
        for nxt in sorted(adj[cur]):
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                ready.append(nxt)
    for rem in sorted(set(nodes.keys()) - set(topo)):
        topo.append(rem)

    supplied_by_node: dict[str, list[set[str]]] = {}
    unsupplied: dict[str, tuple[str, ...]] = {}
    budget_exhausted: list[str] = []
    for nid in topo:
        node = nodes[nid]
        defs = {str(t).strip() for t in (node.get("defines_terms") or []) if str(t).strip()}
        holds = {str(t).strip() for t in (node.get("holds_on") or []) if str(t).strip()}
        if str(node.get("bucket", "")) != "DERIVED":
            supplied_by_node[nid] = [defs | holds]
            continue

        routes = _group_incoming_routes(incoming[nid])
        if not routes:
            missing = tuple(sorted(t for t in holds if t not in defs))
            if missing:
                supplied_by_node[nid] = [set(defs)]
                if subset_ids is None or nid in subset_ids:
                    unsupplied[nid] = missing
            else:
                supplied_by_node[nid] = [defs | holds]
            continue

        satisfied_sets: list[set[str]] = []
        best_missing: tuple[str, ...] | None = None
        route_truncated = False
        for route in routes:
            applied: set[str] = set()
            discharged: set[str] = set()
            parents: list[str] = []
            for edge in route:
                for t in edge.get("terms_applied") or []:
                    ts = str(t).strip()
                    if ts:
                        applied.add(ts)
                for dt in edge.get("discharged_terms") or []:
                    dts = str(dt).strip()
                    if dts:
                        discharged.add(dts)
                p = str(edge.get("from_id", ""))
                if p in supplied_by_node and p not in parents:
                    parents.append(p)
            parent_choices = [supplied_by_node[p] for p in parents] or [[set()]]
            combos, was_truncated = _bounded_product(
                parent_choices,
                limit=4096,
                relevant_terms=holds | applied,
            )
            route_truncated = route_truncated or was_truncated
            for combo in combos:
                avail = set(defs)
                for pset in combo:
                    avail.update(pset)
                remaining = avail - discharged
                missing_set = {t for t in applied if t not in avail} | {
                    t for t in holds if t not in remaining
                }
                missing = tuple(sorted(missing_set))
                if not missing:
                    propagated = remaining | defs | holds
                    if propagated not in satisfied_sets:
                        satisfied_sets.append(propagated)
                elif best_missing is None or len(missing) < len(best_missing):
                    best_missing = missing

        if satisfied_sets:
            supplied_by_node[nid] = satisfied_sets
        else:
            # Do NOT leak unsupplied holds downstream as if supplied
            supplied_by_node[nid] = [set(defs)]
            if subset_ids is None or nid in subset_ids:
                if route_truncated:
                    budget_exhausted.append(nid)
                else:
                    unsupplied[nid] = best_missing or tuple(sorted(holds))
    return dict(sorted(unsupplied.items())), tuple(sorted(budget_exhausted))


def validate_snapshot_full(
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
) -> StructuralValidationReport:
    """Full global structural validator over the entire candidate snapshot."""
    asym = _check_asymmetric_edges(nodes, edges)
    cycles = _detect_deductive_cycle_nodes(nodes, edges)
    unsupplied, budget_exhausted = _check_term_supply(nodes, edges, subset_ids=None)
    artifact_count = sum(len(n.get("artifacts") or []) for n in nodes.values())
    valid = not asym and not cycles and not unsupplied and not budget_exhausted
    return StructuralValidationReport(
        valid=valid,
        cycle_nodes=cycles,
        asymmetric_edges=asym,
        unsupplied_term_nodes=unsupplied,
        visited_artifact_count=artifact_count,
        validated_node_count=len(nodes),
        mode="full",
        budget_exhausted_nodes=budget_exhausted,
    )


def validate_snapshot_incremental(
    base_nodes: Mapping[str, Mapping[str, Any]],
    base_edges: Mapping[str, Mapping[str, Any]],
    delta: GraphPatchDelta,
) -> StructuralValidationReport:
    """Incremental structural validator guaranteed equivalent to full validation on the candidate snapshot.

    - Checks global deductive reachability/cycles so remote cycles u->v closing distant v->...->u are caught.
    - Checks forward-impact term supply including distant consumers of edited term suppliers.
    - Restricts artifact work to the exact artifact-reproduction closure + newly upserted nodes.
    """
    merged_nodes, merged_edges = _apply_delta_merged(base_nodes, base_edges, (delta,))
    changed_terms: set[str] = set()
    changed_nodes: set[str] = set(delta.upsert_nodes.keys()) | set(delta.remove_node_ids)
    for nid in delta.upsert_nodes:
        if nid in base_nodes:
            for t in base_nodes[nid].get("defines_terms") or []:
                changed_terms.add(str(t).strip())
            if str(base_nodes[nid].get("bucket", "")) != "DERIVED":
                for t in base_nodes[nid].get("holds_on") or []:
                    changed_terms.add(str(t).strip())
        for t in delta.upsert_nodes[nid].get("defines_terms") or []:
            changed_terms.add(str(t).strip())
        if str(delta.upsert_nodes[nid].get("bucket", "")) != "DERIVED":
            for t in delta.upsert_nodes[nid].get("holds_on") or []:
                changed_terms.add(str(t).strip())
    for rn in delta.remove_node_ids:
        if rn in base_nodes:
            for t in base_nodes[rn].get("defines_terms") or []:
                changed_terms.add(str(t).strip())
            if str(base_nodes[rn].get("bucket", "")) != "DERIVED":
                for t in base_nodes[rn].get("holds_on") or []:
                    changed_terms.add(str(t).strip())
    for eid, edata in delta.upsert_edges.items():
        changed_nodes.add(str(edata.get("from_id", "")))
        changed_nodes.add(str(edata.get("to_id", "")))
    for re_id in delta.remove_edge_ids:
        if re_id in base_edges:
            changed_nodes.add(str(base_edges[re_id].get("from_id", "")))
            changed_nodes.add(str(base_edges[re_id].get("to_id", "")))

    impact_nodes = compute_forward_impact_closure(
        changed_node_ids=sorted(n for n in changed_nodes if n in merged_nodes),
        nodes=merged_nodes,
        edges=merged_edges,
        changed_terms=sorted(t for t in changed_terms if t),
    )
    repro_nodes = compute_artifact_reproduction_closure(
        changed_artifact_paths=sorted(delta.changed_artifact_paths),
        nodes=merged_nodes,
    )
    touched_artifact_nodes = set(repro_nodes) | {n for n in delta.upsert_nodes if n in merged_nodes}
    visited_artifacts = sum(len(merged_nodes[n].get("artifacts") or []) for n in touched_artifact_nodes)

    asym = _check_asymmetric_edges(merged_nodes, merged_edges)
    cycles = _detect_deductive_cycle_nodes(merged_nodes, merged_edges)
    unsupplied, budget_exhausted = _check_term_supply(
        merged_nodes,
        merged_edges,
        subset_ids=impact_nodes if impact_nodes else frozenset(),
    )
    valid = not asym and not cycles and not unsupplied and not budget_exhausted
    return StructuralValidationReport(
        valid=valid,
        cycle_nodes=cycles,
        asymmetric_edges=asym,
        unsupplied_term_nodes=dict(sorted(unsupplied.items())),
        visited_artifact_count=visited_artifacts,
        validated_node_count=len(impact_nodes) if impact_nodes else len(delta.upsert_nodes),
        mode="incremental",
        budget_exhausted_nodes=budget_exhausted,
    )


def validate_joint_proposals(
    base_nodes: Mapping[str, Mapping[str, Any]],
    base_edges: Mapping[str, Mapping[str, Any]],
    deltas: Sequence[GraphPatchDelta],
) -> tuple[list[StructuralValidationReport], StructuralValidationReport]:
    """Validate each proposal individually AND their joint union to catch cross-proposal cycles (T4)."""
    individual_reports = [validate_snapshot_incremental(base_nodes, base_edges, d) for d in deltas]
    merged_nodes, merged_edges = _apply_delta_merged(
        base_nodes,
        base_edges,
        deltas,
        merge_endpoints=len(deltas) > 1,
    )
    joint_report = validate_snapshot_full(merged_nodes, merged_edges)
    return individual_reports, joint_report


__all__ = [
    "DEDUCTIVE_KINDS",
    "GraphPatchDelta",
    "StructuralValidationReport",
    "compute_artifact_reproduction_closure",
    "compute_backward_support_closure",
    "compute_forward_impact_closure",
    "validate_joint_proposals",
    "validate_snapshot_full",
    "validate_snapshot_incremental",
]
