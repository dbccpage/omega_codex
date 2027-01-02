"""Per-route term supply, owed propagation, and claim correspondence.

The paper compiler calls this module. It does not keep a second owed or holds pass.

AuthorityEffect: None.
"""

from __future__ import annotations

from itertools import product
from typing import Any, Dict, List, Set, Tuple

from ..domain.models.dag_compile import DagCompileError
from ..domain.ports.dag_v2_reader_port import DagV2StoreSnapshot
from ..domain.rop import Err, Ok, Result


def verify_claim_correspondence(
    *,
    nid: str,
    node: Dict[str, Any],
    expected_sha: str,
    require_explicit: bool,
) -> DagCompileError | None:
    if str(node.get("bucket", "")) != "DERIVED":
        return None
    claim_alignment = node.get("claim_alignment")
    alignment_matched = False
    if claim_alignment is not None:
        if not isinstance(claim_alignment, dict):
            return DagCompileError(
                code="CLAIM_CORRESPONDENCE_VIOLATION",
                message=f"Node {nid} has malformed claim_alignment metadata.",
                http_status=422,
                details={"node_id": nid},
            )
        align_status = str(claim_alignment.get("status", "")).strip()
        if align_status != "MATCHED":
            return DagCompileError(
                code="CLAIM_CORRESPONDENCE_VIOLATION",
                message=(
                    f"Node {nid} claim_alignment status is {align_status!r}; "
                    "matching claim-to-evidence correspondence is required."
                ),
                http_status=422,
                details={"node_id": nid, "claim_alignment_status": align_status},
            )
        rev_sha = claim_alignment.get("reviewed_statement_sha256")
        if not isinstance(rev_sha, str) or not rev_sha.strip() or rev_sha.strip() != expected_sha:
            return DagCompileError(
                code="CLAIM_CORRESPONDENCE_VIOLATION",
                message=(
                    f"Node {nid} claim_alignment is missing reviewed_statement_sha256 "
                    "or is bound to stale or malformed statement_sha256."
                ),
                http_status=422,
                details={"node_id": nid},
            )
        alignment_matched = True

    discrepancy = node.get("discrepancy_record")
    if isinstance(discrepancy, dict) and discrepancy and not alignment_matched:
        return DagCompileError(
            code="CLAIM_CORRESPONDENCE_VIOLATION",
            message=f"Node {nid} carries an unresolved discrepancy_record without MATCHED claim_alignment.",
            http_status=422,
            details={"node_id": nid},
        )

    has_formal_or_check_artifact = False
    for loc in node.get("artifacts") or []:
        if not isinstance(loc, dict):
            continue
        if loc.get("kind") in ("lean_decl", "rust_check"):
            has_formal_or_check_artifact = True
        if "correspondence_status" in loc:
            loc_status = str(loc.get("correspondence_status", "")).strip()
            if loc_status != "MATCHED":
                return DagCompileError(
                    code="CLAIM_CORRESPONDENCE_VIOLATION",
                    message=(
                        f"Node {nid} artifact ({loc.get('kind')}) has correspondence_status "
                        f"{loc_status!r}; MATCHED required."
                    ),
                    http_status=422,
                    details={"node_id": nid, "correspondence_status": loc_status},
                )

    if require_explicit and has_formal_or_check_artifact and not alignment_matched:
        return DagCompileError(
            code="CLAIM_CORRESPONDENCE_UNREVIEWED",
            message=(
                f"Node {nid} has verification artifacts but lacks explicit MATCHED claim_alignment "
                "(locator presence and valid hashes do not establish claim correspondence)."
            ),
            http_status=422,
            details={"node_id": nid},
        )
    return None


def group_incoming_edges(edges: List[Dict[str, Any]]) -> List[List[Dict[str, Any]]]:
    grouped: Dict[str, List[Dict[str, Any]]] = {}
    ungrouped: List[Dict[str, Any]] = []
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
    routes: List[List[Dict[str, Any]]] = []
    for gid in sorted(grouped):
        routes.append(grouped[gid] + ungrouped)
    return routes


def evaluate_routes_terms_and_owed(
    ordered_ids: List[str],
    deductive_edges: List[Dict[str, Any]],
    store: DagV2StoreSnapshot,
    *,
    require_explicit: bool = False,
) -> Result[Tuple[Dict[str, bool], Dict[str, List[str]]], DagCompileError]:
    """Evaluate term supply, OWED propagation, and transitive holds_on jointly per route.

    Prevents cross-route conflation where one route is non-OWED (missing terms) and a
    sibling route supplies terms (but depends on an OWED premise).
    """
    parents_by_child: Dict[str, List[Dict[str, Any]]] = {nid: [] for nid in ordered_ids}
    for edge in deductive_edges:
        from_id = str(edge.get("from_id", ""))
        to_id = str(edge.get("to_id", ""))
        if from_id in parents_by_child and to_id in parents_by_child:
            parents_by_child[to_id].append(edge)

    # Each node stores list of valid route states: (supplied_terms_set, is_owed, active_holds_tuple)
    valid_states: Dict[str, List[Tuple[Set[str], bool, Tuple[str, ...]]]] = {}
    has_owed_map: Dict[str, bool] = {}
    holds_map: Dict[str, List[str]] = {}

    for nid in ordered_ids:
        node = store.nodes[nid]
        bucket = str(node.get("bucket", ""))
        status_detail = str(node.get("status_detail", ""))
        gate_status = str(node.get("gate_status", ""))
        intrinsic_owed = (
            (bucket == "OWED" and status_detail != "SUPPLIED_HOST_TERMS")
            or (bucket == "DERIVED" and gate_status == "OWED")
        )
        local_defs = {str(t).strip() for t in (node.get("defines_terms") or []) if str(t).strip()}
        local_holds_list: List[str] = []
        for t in node.get("holds_on") or []:
            ts = str(t).strip()
            if ts and ts not in local_holds_list:
                local_holds_list.append(ts)
        local_holds_set = set(local_holds_list)

        incoming_ded = parents_by_child[nid]
        if bucket != "DERIVED":
            # Non-DERIVED node: still propagate holds_on if it has incoming routes, else use local_holds
            routes = group_incoming_edges(incoming_ded)
            states_here: List[Tuple[Set[str], bool, Tuple[str, ...]]] = []
            if routes:
                for route in routes:
                    discharged_here = {
                        str(dt).strip()
                        for e in route
                        for dt in (e.get("discharged_terms") or [])
                        if str(dt).strip()
                    }
                    route_parents = list(
                        dict.fromkeys(
                            str(e.get("from_id", ""))
                            for e in route
                            if str(e.get("from_id", "")) in valid_states
                        )
                    )
                    parent_choices = [valid_states[p] for p in route_parents] or [[(set(), False, ())]]
                    for idx, combo in enumerate(product(*parent_choices)):
                        if idx >= 64:
                            break
                        r_owed = intrinsic_owed or any(st[1] for st in combo)
                        r_holds: List[str] = []
                        for _, _, pholds in combo:
                            for t in pholds:
                                if t not in discharged_here and t not in r_holds:
                                    r_holds.append(t)
                        for t in local_holds_list:
                            if t not in discharged_here and t not in r_holds:
                                r_holds.append(t)
                        r_supply = local_defs | local_holds_set
                        states_here.append((r_supply, r_owed, tuple(r_holds)))
            if not states_here:
                states_here.append((local_defs | local_holds_set, intrinsic_owed, tuple(local_holds_list)))
            valid_states[nid] = states_here
            non_owed = [st for st in states_here if not st[1]]
            chosen = non_owed[0] if non_owed else states_here[0]
            has_owed_map[nid] = chosen[1]
            holds_map[nid] = list(chosen[2])
            continue

        if not incoming_ded:
            if not local_holds_list:
                return Err(
                    DagCompileError(
                        code="TERMS_SUPPLIED_VIOLATION",
                        message=f"DERIVED node {nid} has empty holds_on closure.",
                        http_status=422,
                        details={"node_id": nid},
                    )
                )
            if store.terms_catalog or require_explicit:
                missing = [t for t in local_holds_list if t not in local_defs]
                if missing:
                    return Err(
                        DagCompileError(
                            code="TERMS_SUPPLIED_VIOLATION",
                            message=(
                                f"DERIVED node {nid} uses un-supplied term(s): {', '.join(missing)} "
                                "(terms_catalog membership does not supply terms)."
                            ),
                            http_status=422,
                            details={"node_id": nid, "missing_terms": missing},
                        )
                    )
            valid_states[nid] = [(local_defs | local_holds_set, intrinsic_owed, tuple(local_holds_list))]
            has_owed_map[nid] = intrinsic_owed
            holds_map[nid] = list(local_holds_list)
            continue

        routes = group_incoming_edges(incoming_ded)
        satisfied_states: List[Tuple[Set[str], bool, Tuple[str, ...]]] = []
        best_missing: List[str] | None = None
        budget_exhausted = False
        search_limit = 4096

        for route in routes:
            applied_terms: List[str] = []
            discharged_here: Set[str] = set()
            route_parents: List[str] = []
            for edge in route:
                for t in edge.get("terms_applied") or []:
                    ts = str(t).strip()
                    if ts and ts not in applied_terms:
                        applied_terms.append(ts)
                for dt in edge.get("discharged_terms") or []:
                    dts = str(dt).strip()
                    if dts:
                        discharged_here.add(dts)
                p = str(edge.get("from_id", ""))
                if p in valid_states and p not in route_parents:
                    route_parents.append(p)

            parent_choices = [valid_states[p] for p in route_parents] or [[(set(), False, ())]]
            total_combos = 1
            for ch in parent_choices:
                total_combos *= max(1, len(ch))
            if total_combos > search_limit:
                relevant = local_holds_set | set(applied_terms)
                pruned_choices: List[List[Tuple[Set[str], bool, Tuple[str, ...]]]] = []
                for ch in parent_choices:
                    seen_proj: Dict[Tuple[frozenset[str], bool], Tuple[Set[str], bool, Tuple[str, ...]]] = {}
                    for pset, powed, pholds in ch:
                        proj_key = (frozenset(pset & relevant), powed)
                        if proj_key not in seen_proj:
                            seen_proj[proj_key] = (pset, powed, pholds)
                    pruned_choices.append(list(seen_proj.values()))
                parent_choices = pruned_choices

            for combos_checked, combo in enumerate(product(*parent_choices), start=1):
                if combos_checked > search_limit:
                    budget_exhausted = True
                    break
                supplied_here = set(local_defs)
                route_owed = intrinsic_owed
                route_holds: List[str] = []
                for pset, powed, pholds in combo:
                    supplied_here.update(pset)
                    route_owed = route_owed or powed
                    for t in pholds:
                        if t not in discharged_here and t not in route_holds:
                            route_holds.append(t)
                for t in local_holds_list:
                    if t not in route_holds:
                        route_holds.append(t)

                remaining_here = supplied_here - discharged_here
                missing: List[str] = [t for t in applied_terms if t not in supplied_here]
                for t in local_holds_list:
                    if t not in remaining_here and t not in missing:
                        missing.append(t)
                if not missing:
                    if not route_holds:
                        return Err(
                            DagCompileError(
                                code="TERMS_SUPPLIED_VIOLATION",
                                message=f"DERIVED node {nid} has empty holds_on closure.",
                                http_status=422,
                                details={"node_id": nid},
                            )
                        )
                    propagated = remaining_here | local_defs | local_holds_set
                    state = (propagated, route_owed, tuple(route_holds))
                    if state not in satisfied_states:
                        satisfied_states.append(state)
                elif best_missing is None or len(missing) < len(best_missing):
                    best_missing = missing

        if not satisfied_states:
            if budget_exhausted:
                return Err(
                    DagCompileError(
                        code="TERMS_SEARCH_BUDGET_EXHAUSTED",
                        message=(
                            f"DERIVED node {nid} term-route search exhausted limit ({search_limit}) "
                            "without finding a valid witness or exhaustive refutation."
                        ),
                        http_status=422,
                        details={
                            "node_id": nid,
                            "search_limit": search_limit,
                            "route_count": len(routes),
                        },
                    )
                )
            return Err(
                DagCompileError(
                    code="TERMS_SUPPLIED_VIOLATION",
                    message=(
                        f"DERIVED node {nid} uses un-supplied term(s): {', '.join(best_missing or local_holds_list)} "
                        "(each deductive route must supply its required terms without cross-group borrowing or catalog bypass)."
                    ),
                    http_status=422,
                    details={
                        "node_id": nid,
                        "missing_terms": best_missing or local_holds_list,
                        "route_count": len(routes),
                    },
                )
            )
        # Order clean non-OWED valid routes ahead of OWED valid routes
        satisfied_states.sort(key=lambda st: (st[1], st[2]))
        valid_states[nid] = satisfied_states
        chosen = satisfied_states[0]
        has_owed_map[nid] = chosen[1]
        holds_map[nid] = list(chosen[2])

    return Ok((has_owed_map, holds_map))
