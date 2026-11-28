//! Per-route term supply for the DAG v2 gate.
//!
//! Route grouping and the bounded term product live here so `gate` stays the
//! nine-check orchestrator.

use crate::dag_v2::model::{Bucket, EdgeTransitionV2};
use crate::dag_v2::store::LoadedStore;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn group_incoming_routes<'a>(edges: &[&'a EdgeTransitionV2]) -> Vec<Vec<&'a EdgeTransitionV2>> {
    let mut grouped: BTreeMap<String, Vec<&'a EdgeTransitionV2>> = BTreeMap::new();
    let mut ungrouped: Vec<&'a EdgeTransitionV2> = Vec::new();
    for &edge in edges {
        let clean_groups: Vec<String> = edge
            .premise_group_ids
            .iter()
            .map(|g| g.trim())
            .filter(|g| !g.is_empty())
            .map(str::to_string)
            .collect();
        if clean_groups.is_empty() {
            ungrouped.push(edge);
        } else {
            for gid in clean_groups {
                grouped.entry(gid).or_default().push(edge);
            }
        }
    }
    if grouped.is_empty() {
        return if ungrouped.is_empty() {
            Vec::new()
        } else {
            vec![ungrouped]
        };
    }
    grouped
        .into_values()
        .map(|mut g_edges| {
            g_edges.extend(ungrouped.iter().copied());
            g_edges
        })
        .collect()
}

fn bounded_term_product_with_relevance(
    choices: &[&[BTreeSet<String>]],
    relevant: &BTreeSet<String>,
    limit: usize,
) -> (Vec<BTreeSet<String>>, bool) {
    let mut exact_est: usize = 1;
    let mut exceeds_limit = false;
    for group in choices {
        if !group.is_empty() {
            match exact_est.checked_mul(group.len()) {
                Some(prod) if prod <= limit => exact_est = prod,
                _ => {
                    exceeds_limit = true;
                    break;
                }
            }
        }
    }

    let pruned_owned: Vec<Vec<BTreeSet<String>>> = if exceeds_limit {
        choices
            .iter()
            .map(|group| {
                let mut seen_proj: BTreeSet<BTreeSet<String>> = BTreeSet::new();
                let mut kept: Vec<BTreeSet<String>> = Vec::new();
                for item in *group {
                    let proj: BTreeSet<String> = item.intersection(relevant).cloned().collect();
                    if seen_proj.insert(proj) {
                        kept.push(item.clone());
                    }
                }
                kept
            })
            .collect()
    } else {
        Vec::new()
    };

    let active_groups: Vec<&[BTreeSet<String>]> = if exceeds_limit {
        pruned_owned.iter().map(Vec::as_slice).collect()
    } else {
        choices.to_vec()
    };

    let mut rows: Vec<BTreeSet<String>> = vec![BTreeSet::new()];
    let mut truncated = false;
    for group in active_groups {
        if group.is_empty() {
            continue;
        }
        let mut next_rows: Vec<BTreeSet<String>> = Vec::new();
        'outer: for prefix in &rows {
            for item in group {
                let mut merged = prefix.clone();
                merged.extend(item.iter().cloned());
                if !next_rows.contains(&merged) {
                    if next_rows.len() >= limit {
                        truncated = true;
                        break 'outer;
                    }
                    next_rows.push(merged);
                }
            }
        }
        rows = next_rows;
    }
    (rows, truncated)
}

struct RouteWitnessSearch {
    satisfied: Vec<BTreeSet<String>>,
    best_missing: Option<Vec<String>>,
    truncated: bool,
}

fn search_route_witnesses(
    routes: &[Vec<&EdgeTransitionV2>],
    local_defs: &BTreeSet<String>,
    required: &BTreeSet<String>,
    supplied_by_node: &BTreeMap<&str, Vec<BTreeSet<String>>>,
) -> RouteWitnessSearch {
    let mut satisfied: Vec<BTreeSet<String>> = Vec::new();
    let mut best_missing: Option<Vec<String>> = None;
    let mut truncated = false;
    for route in routes {
        let mut discharged: BTreeSet<String> = BTreeSet::new();
        let mut applied: BTreeSet<String> = BTreeSet::new();
        let mut parent_ids: Vec<&str> = Vec::new();
        for edge in route {
            for dt in &edge.discharged_terms {
                let clean = dt.trim();
                if !clean.is_empty() {
                    discharged.insert(clean.to_string());
                }
            }
            for ta in &edge.terms_applied {
                let clean = ta.trim();
                if !clean.is_empty() {
                    applied.insert(clean.to_string());
                }
            }
            let pid = edge.from_id.as_str();
            if supplied_by_node.contains_key(pid) && !parent_ids.contains(&pid) {
                parent_ids.push(pid);
            }
        }
        let parent_choices: Vec<&[BTreeSet<String>]> = parent_ids
            .iter()
            .filter_map(|p| supplied_by_node.get(p).map(Vec::as_slice))
            .collect();
        let mut relevant: BTreeSet<String> = applied.clone();
        relevant.extend(required.iter().cloned());
        let (combos, was_truncated) =
            bounded_term_product_with_relevance(&parent_choices, &relevant, 4096);
        truncated = truncated || was_truncated;
        for combo in combos {
            let mut avail = local_defs.clone();
            avail.extend(combo);
            let remaining: BTreeSet<String> = avail.difference(&discharged).cloned().collect();
            let mut missing: Vec<String> = Vec::new();
            for t in &applied {
                if !avail.contains(t) {
                    missing.push(t.clone());
                }
            }
            for t in required {
                if !remaining.contains(t) && !missing.contains(t) {
                    missing.push(t.clone());
                }
            }
            if missing.is_empty() {
                let mut propagated = remaining;
                propagated.extend(local_defs.iter().cloned());
                if !satisfied.contains(&propagated) {
                    satisfied.push(propagated);
                }
            } else if best_missing
                .as_ref()
                .map_or(true, |b| missing.len() < b.len())
            {
                best_missing = Some(missing);
            }
        }
    }
    RouteWitnessSearch {
        satisfied,
        best_missing,
        truncated,
    }
}

pub(crate) fn evaluate_terms_supplied_per_route(store: &LoadedStore, terms_fail: &mut Vec<String>) {
    let mut incoming_ded: BTreeMap<&str, Vec<&EdgeTransitionV2>> = store
        .nodes
        .keys()
        .map(|k| (k.as_str(), Vec::new()))
        .collect();
    let mut in_deg: BTreeMap<&str, usize> = store.nodes.keys().map(|k| (k.as_str(), 0)).collect();
    let mut adj: BTreeMap<&str, Vec<&str>> = store
        .nodes
        .keys()
        .map(|k| (k.as_str(), Vec::new()))
        .collect();

    for (_, edge) in store.edges.values() {
        if !edge.is_deductive {
            continue;
        }
        if store.nodes.contains_key(&edge.from_id) && store.nodes.contains_key(&edge.to_id) {
            if let Some(list) = incoming_ded.get_mut(edge.to_id.as_str()) {
                list.push(edge);
            }
            if let Some(d) = in_deg.get_mut(edge.to_id.as_str()) {
                *d += 1;
            }
            if let Some(list) = adj.get_mut(edge.from_id.as_str()) {
                list.push(edge.to_id.as_str());
            }
        }
    }

    let mut queue: VecDeque<&str> = in_deg
        .iter()
        .filter_map(|(k, d)| (*d == 0).then_some(*k))
        .collect();
    let mut topo: Vec<&str> = Vec::with_capacity(store.nodes.len());
    let mut in_topo: BTreeSet<&str> = BTreeSet::new();
    while let Some(u) = queue.pop_front() {
        topo.push(u);
        in_topo.insert(u);
        if let Some(nbrs) = adj.get(u) {
            for &v in nbrs {
                if let Some(d) = in_deg.get_mut(v) {
                    *d -= 1;
                    if *d == 0 {
                        queue.push_back(v);
                    }
                }
            }
        }
    }
    for k in store.nodes.keys() {
        if !in_topo.contains(k.as_str()) {
            topo.push(k.as_str());
        }
    }

    let mut supplied_by_node: BTreeMap<&str, Vec<BTreeSet<String>>> = BTreeMap::new();
    for nid in topo {
        let Some((_, node)) = store.nodes.get(nid) else {
            continue;
        };
        let local_defs: BTreeSet<String> = node
            .defines_terms
            .iter()
            .map(|t| t.trim())
            .filter(|t| !t.is_empty())
            .map(str::to_string)
            .collect();
        let local_holds: BTreeSet<String> = node
            .holds_on
            .iter()
            .map(|t| t.trim())
            .filter(|t| !t.is_empty())
            .map(str::to_string)
            .collect();
        let inc_edges = incoming_ded.get(nid).map(Vec::as_slice).unwrap_or(&[]);
        let routes = group_incoming_routes(inc_edges);

        if !matches!(node.bucket, Bucket::Derived) {
            let external_holds: BTreeSet<String> =
                local_holds.difference(&local_defs).cloned().collect();
            if routes.is_empty() {
                if !external_holds.is_empty() {
                    let missing: Vec<String> = external_holds.iter().cloned().collect();
                    terms_fail.push(format!(
                        "MISSING_SUPPLIES_TERMS_EDGE: node '{nid}' holds on unsupplied external term(s) [{}] without incoming deductive route",
                        missing.join(", ")
                    ));
                }
                supplied_by_node.insert(nid, vec![local_defs]);
                continue;
            }
            let search = search_route_witnesses(&routes, &local_defs, &external_holds, &supplied_by_node);
            if !search.satisfied.is_empty() {
                supplied_by_node.insert(nid, search.satisfied);
            } else if search.truncated {
                terms_fail.push(format!(
                    "TERMS_SEARCH_BUDGET_EXHAUSTED: node '{nid}' term-route search exhausted cap (4096) without finding a valid witness or exhaustive refutation"
                ));
                supplied_by_node.insert(nid, vec![local_defs]);
            } else {
                let missing = search
                    .best_missing
                    .unwrap_or_else(|| external_holds.iter().cloned().collect());
                terms_fail.push(format!(
                    "TERMS_SUPPLIED_VIOLATION: node '{nid}' lacks a deductive route supplying required term(s) [{}]",
                    missing.join(", ")
                ));
                supplied_by_node.insert(nid, vec![local_defs]);
            }
            continue;
        }

        // Bucket::Derived: every required term must be supplied by >= 1 deductive route (no catalog bypass)
        if routes.is_empty() {
            if !local_holds.is_empty() {
                let missing: Vec<String> = local_holds.iter().cloned().collect();
                terms_fail.push(format!(
                    "TERMS_SUPPLIED_VIOLATION: DERIVED node '{nid}' uses unsupplied term(s) [{}] without incoming deductive route (terms_catalog membership does not supply terms)",
                    missing.join(", ")
                ));
            }
            supplied_by_node.insert(nid, vec![BTreeSet::new()]);
            continue;
        }

        let search = search_route_witnesses(&routes, &local_defs, &local_holds, &supplied_by_node);
        if !search.satisfied.is_empty() {
            supplied_by_node.insert(nid, search.satisfied);
        } else if search.truncated {
            terms_fail.push(format!(
                "TERMS_SEARCH_BUDGET_EXHAUSTED: DERIVED node '{nid}' term-route search exhausted cap (4096) without finding a valid witness or exhaustive refutation"
            ));
            supplied_by_node.insert(nid, vec![BTreeSet::new()]);
        } else {
            let missing = search
                .best_missing
                .unwrap_or_else(|| local_holds.iter().cloned().collect());
            terms_fail.push(format!(
                "TERMS_SUPPLIED_VIOLATION: DERIVED node '{nid}' lacks a deductive route supplying required term(s) [{}] (cross-group borrowing and catalog bypass forbidden)",
                missing.join(", ")
            ));
            supplied_by_node.insert(nid, vec![BTreeSet::new()]);
        }
    }

    // Validate supplies_terms edges do not claim terms not provided by from_id
    for (eid, (_, edge)) in &store.edges {
        if !matches!(edge.kind, crate::dag_v2::model::EdgeKind::SuppliesTerms) {
            continue;
        }
        let Some((_, from_node)) = store.nodes.get(&edge.from_id) else {
            continue;
        };
        let mut from_terms: BTreeSet<String> = from_node
            .defines_terms
            .iter()
            .map(|t| t.trim().to_string())
            .filter(|t| !t.is_empty())
            .collect();
        if let Some(sets) = supplied_by_node.get(edge.from_id.as_str()) {
            for s in sets {
                from_terms.extend(s.iter().cloned());
            }
        }
        if from_terms.is_empty() {
            terms_fail.push(format!(
                "SPURIOUS_SUPPLIES_TERMS_EDGE: edge '{eid}' source '{}' defines or supplies no terms",
                edge.from_id
            ));
            continue;
        }
        if !edge.terms_applied.is_empty() {
            for t in &edge.terms_applied {
                if !from_terms.contains(t) {
                    terms_fail.push(format!(
                        "SPURIOUS_SUPPLIES_TERMS_EDGE: edge '{eid}' claims terms_applied '{t}' not provided by '{}'",
                        edge.from_id
                    ));
                }
            }
        } else if edge.premise_group_ids.is_empty() && edge.discharged_terms.is_empty() {
            if let Some((_, to_node)) = store.nodes.get(&edge.to_id) {
                let to_holds: BTreeSet<String> = to_node
                    .holds_on
                    .iter()
                    .map(|t| t.trim().to_string())
                    .collect();
                if from_terms.is_disjoint(&to_holds) {
                    terms_fail.push(format!(
                        "SPURIOUS_SUPPLIES_TERMS_EDGE: '{} -> {}' has supplies_terms edge not matched by holds_on",
                        edge.from_id, edge.to_id
                    ));
                }
            }
        }
    }
}
