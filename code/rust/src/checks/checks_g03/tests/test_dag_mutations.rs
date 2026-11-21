//! Structural mutations of the canonical DAG that the validator must refuse, each followed
//! by a revert after which the DAG validates with the canonical counts again:
//! cycle injection at several depths, admission edge drops and spoofs, undeclared debts,
//! catalog tampering, missing endpoints, dangling node ids in text, bucket and status
//! tampering, ordering violations, and promotion of open bridge obligations.

mod common;

use checks_g03::pyjson::J;
use common::*;

const CYCLE: &str = "Cycle detected in derivation DAG involving nodes:";

fn missing_edge(node_id: &str, provider: &str) -> String {
    format!("Node {node_id} is missing required 'supplies_terms' edge(s) from OWED provider(s): ['{provider}']")
}

fn drop_edge(from: &'static str, to: &'static str, expect: &str) {
    break_and_recover(|d| pop_edge(d, from, to), |d, (idx, e)| edges(d).insert(idx, e), &[expect]);
}

fn admissions<'a>(d: &'a mut J, id: &str) -> &'a mut Vec<J> {
    list(node(d, id), "holds_on")
}

// --- acyclicity -------------------------------------------------------------------------

#[test]
fn cycle_injection_2node_fails_and_recovers() {
    break_with_edges(vec![edge("DER-02", "DER-01", "derives", "Artificial 2-node cycle back-edge.")], &[CYCLE, "DER-01", "DER-02"]);
}

#[test]
fn cycle_injection_multihop_fails_and_recovers() {
    break_with_edges(vec![edge("DER-06", "DER-01", "derives", "Artificial multi-hop cycle back-edge.")], &[CYCLE, "DER-01", "DER-06"]);
}

#[test]
fn cycle_injection_layer6_cross_depth_fails_and_recovers() {
    break_with_edges(
        vec![edge("DER-57", "DER-42", "derives", "Artificial Layer 6 cross-depth back-edge.")],
        &[CYCLE, "DER-42", "DER-57"],
    );
}

#[test]
fn cycle_injection_layer4_to_layer6_fails_and_recovers() {
    break_with_edges(
        vec![edge("DER-74", "DER-53", "derives", "Artificial Layer 4-6 cycle back-edge.")],
        &[CYCLE, "DER-53", "DER-74"],
    );
}

#[test]
fn cycle_injection_terminal_sinks_reports_exactly_those_nodes() {
    break_with_edges(
        vec![
            edge("IMG-09", "IMG-10", "extends_to", "Forward link."),
            edge("IMG-10", "IMG-09", "extends_to", "Backward link."),
        ],
        &["Cycle detected in derivation DAG involving nodes: ['IMG-09', 'IMG-10']"],
    );
}

#[test]
fn self_loop_fails_and_recovers() {
    break_with_edges(vec![edge("DER-01", "DER-01", "derives", "Self loop.")], &["Self-loop on node 'DER-01' is forbidden"]);
}

#[test]
fn discharged_obligation_needs_a_checked_result() {
    break_and_recover(
        |d| {
            let e1 = pop_edge(d, "DER-14401", "OWE-32");
            let e2 = pop_edge(d, "DER-360", "OWE-32");
            (e1, e2)
        },
        |d, ((idx1, e1), (idx2, e2))| {
            edges(d).insert(idx2, e2);
            edges(d).insert(idx1, e1);
        },
        &["Discharged obligation OWE-32 must be OWED with an incoming extends_to edge from a DERIVED node with verified Lean theorems"],
    );
}

// --- admission edges --------------------------------------------------------------------

#[test]
fn admission_edge_drop_s0_host_fails_and_recovers() {
    drop_edge("OWE-01", "DER-01", &missing_edge("DER-01", "OWE-01"));
}

#[test]
fn admission_edge_drop_bridge_debts_fails_and_recovers() {
    for (dst, provider) in [("DER-22", "OWE-08"), ("DER-12", "OWE-12"), ("DER-23", "OWE-07"), ("DER-23", "OWE-13")] {
        drop_edge(provider, dst, &missing_edge(dst, provider));
    }
}

#[test]
fn admission_edge_drop_path_amplitude_fails_and_recovers() {
    drop_edge("OWE-118", "DER-344", &missing_edge("DER-344", "OWE-118"));
}

#[test]
fn admission_edge_drop_with_compensating_edge_fails_and_recovers() {
    break_and_recover(
        |d| {
            let saved = pop_edge(d, "OWE-02", "DER-01");
            edges(d).push(edge("DER-01", "DER-05", "derives", "Compensating edge."));
            saved
        },
        |d, (idx, e)| {
            edges(d).pop();
            edges(d).insert(idx, e);
        },
        &[&missing_edge("DER-01", "OWE-02")],
    );
}

#[test]
fn spurious_admission_edge_fails_and_recovers() {
    break_with_edges(
        vec![edge("OWE-03", "DER-01", "supplies_terms", "Spurious unpriced debt edge.")],
        &["Node DER-01 has 'supplies_terms' edge(s) from ['OWE-03'] not matching its declared holds_on"],
    );
}

fn declare_extra_admission(token: &'static str, expect: &str) {
    break_and_recover(
        |d| admissions(d, "DER-01").push(J::s(token)),
        |d, ()| {
            let list = admissions(d, "DER-01");
            let at = list.iter().position(|a| a.as_str() == Some(token)).unwrap();
            list.remove(at);
        },
        &[expect],
    );
}

#[test]
fn unpriced_debt_injection_fails_and_recovers() {
    declare_extra_admission("S2_symmetric_closure", &missing_edge("DER-01", "OWE-03"));
}

#[test]
fn unresolved_admission_token_fails_and_recovers() {
    declare_extra_admission(
        "unknown_admission_token",
        "Node DER-01 references unresolved admission identifier 'unknown_admission_token' not in terms_catalog",
    );
}

#[test]
fn s0_host_removal_fails_and_recovers() {
    break_and_recover(
        |d| admissions(d, "DER-01").retain(|a| a.as_str() != Some("S0_lean_core_host")),
        |d, ()| admissions(d, "DER-01").insert(0, J::s("S0_lean_core_host")),
        &["DERIVED node DER-01 must declare 'S0_lean_core_host'"],
    );
}

#[test]
fn terms_catalog_provider_bucket_tampering_fails_and_recovers() {
    let set = |d: &mut J, to: &str| d.get_mut("terms_catalog").unwrap().set("S1_off_diagonal_pair_witness", J::s(to));
    break_and_recover(
        |d| set(d, "DER-01"),
        |d, ()| set(d, "OWE-02"),
        &["Admission 'S1_off_diagonal_pair_witness' provider node 'DER-01' must be in bucket OWED or IMAGINED"],
    );
}

// --- endpoints and node ids in text -----------------------------------------------------

#[test]
fn nonexistent_parent_node_fails_and_recovers() {
    break_with_edges(
        vec![edge("DER-999", "DER-01", "derives", "Reference to missing parent node.")],
        &["unknown source node 'DER-999'"],
    );
}

#[test]
fn nonexistent_child_node_fails_and_recovers() {
    break_with_edges(
        vec![edge("DER-01", "OWE-99", "derives", "Reference to missing child node.")],
        &["unknown target node 'OWE-99'"],
    );
}

#[test]
fn dangling_node_reference_in_edge_note_fails_and_recovers() {
    break_with_edges(
        vec![edge("DER-01", "DER-05", "derives", "Dangling reference to OWE-99 in note.")],
        &["Dangling node reference 'OWE-99' in edge[DER-01->DER-05].note"],
    );
}

fn append_to_field(field: &'static str, suffix: &'static str, expect: &str) {
    let text = |d: &mut J| node(d, "DER-01").g(field).as_str().unwrap().to_string();
    break_and_recover(
        |d| {
            let t = text(d);
            node(d, "DER-01").set(field, J::Str(format!("{t}{suffix}")));
        },
        |d, ()| {
            let t = text(d).replace(suffix, "");
            node(d, "DER-01").set(field, J::Str(t));
        },
        &[expect],
    );
}

#[test]
fn dangling_node_reference_in_node_title_fails_and_recovers() {
    append_to_field("title", " References DER-999 in title.", "Dangling node reference 'DER-999' in node[DER-01].title");
}

#[test]
fn dangling_node_reference_in_node_statement_fails_and_recovers() {
    append_to_field(
        "statement",
        " References IMG-99 in statement.",
        "Dangling node reference 'IMG-99' in node[DER-01].statement",
    );
}

// --- buckets and status -----------------------------------------------------------------

#[test]
fn invalid_node_bucket_label_fails_and_recovers() {
    break_and_recover(
        |d| {
            let saved = nodes(d)[0].g("bucket").clone();
            nodes(d)[0].set("bucket", J::s("CONJECTURED"));
            saved
        },
        |d, saved| nodes(d)[0].set("bucket", saved),
        &["has invalid bucket 'CONJECTURED'"],
    );
}

#[test]
fn top_level_bucket_count_mismatch_fails_and_recovers() {
    fn derived(d: &mut J) -> &mut J {
        d.get_mut("buckets").unwrap().get_mut("DERIVED").unwrap()
    }
    break_and_recover(
        |d| {
            let saved = derived(d).g("count").clone();
            derived(d).set("count", J::int(999));
            saved
        },
        |d, saved| derived(d).set("count", saved),
        &["Bucket count mismatch for DERIVED: declared=999, actual=1978"],
    );
}

#[test]
fn bridge_obligation_status_revocation_fails_and_recovers() {
    break_and_recover(
        |d| {
            let saved = node(d, "OWE-12").g("status_detail").clone();
            node(d, "OWE-12").set("status_detail", J::s("DISCHARGED_CLOSED"));
            saved
        },
        |d, saved| node(d, "OWE-12").set("status_detail", saved),
        &["DERIVED_CONDITIONALLY node DER-12 must depend on at least one OWED OPEN_PROOF_OBLIGATION bridge node"],
    );
}

#[test]
fn epistemic_ordering_imagined_to_derived_fails_and_recovers() {
    break_with_edges(
        vec![edge("IMG-01", "DER-01", "extends_to", "Illegal dependency of derived node on imagined node.")],
        &["Epistemic ordering violation: DERIVED node DER-01 cannot depend on IMAGINED node IMG-01"],
    );
}

#[test]
fn epistemic_ordering_imagined_to_owed_fails_and_recovers() {
    break_with_edges(
        vec![edge("IMG-01", "OWE-09", "motivates_bridge", "Illegal dependency of owed node on imagined node.")],
        &["Epistemic ordering violation: OWED node OWE-09 cannot depend on IMAGINED node IMG-01"],
    );
}

#[test]
fn invalid_edge_kind_fails_and_recovers() {
    break_with_edges(vec![edge("DER-01", "DER-05", "implies", "Illegal edge kind.")], &["has invalid kind 'implies'"]);
}

// --- junctions and bridges --------------------------------------------------------------

#[test]
fn unearned_promotion_of_open_bridge_obligations_fails_closed() {
    for bridge in ["OWE-05", "OWE-06", "OWE-07", "OWE-08", "OWE-09", "OWE-10", "OWE-12", "OWE-13"] {
        break_and_recover(
            |d| {
                let n = node(d, bridge);
                let saved = (n.g("bucket").clone(), n.get("status_detail").cloned());
                n.set("bucket", J::s("DERIVED"));
                n.set("status_detail", J::s("LEAN4_AND_RUST_VERIFIED"));
                saved
            },
            |d, (bucket, status)| {
                let n = node(d, bridge);
                n.set("bucket", bucket);
                match status {
                    Some(s) => n.set("status_detail", s),
                    None => {
                        n.remove("status_detail");
                    }
                }
            },
            &["Only OWED or IMAGINED nodes may declare defines_terms"],
        );
    }
}

#[test]
fn unearned_promotion_of_conditional_derivations_fails_closed() {
    for (cond, bridge) in [("DER-12", "OWE-12"), ("DER-22", "OWE-08"), ("DER-23", "OWE-07")] {
        break_and_recover(
            |d| {
                let status = node(d, cond).g("status_detail").clone();
                node(d, cond).set("status_detail", J::s("LEAN4_AND_RUST_VERIFIED"));
                (status, pop_edge(d, bridge, cond))
            },
            |d, (status, (idx, e))| {
                edges(d).insert(idx, e);
                node(d, cond).set("status_detail", status);
            },
            &[&missing_edge(cond, bridge)],
        );
    }
}

#[test]
fn all_admission_edges_come_from_owed_providers() {
    let data = canonical();
    let summary = validate(&data).unwrap();
    assert_canonical_counts(&summary);
    let nodes: std::collections::BTreeMap<_, _> =
        data.g("nodes").items().iter().map(|node| (node.g("id").as_str().unwrap(), node)).collect();
    let terms = data.g("terms_catalog");
    let admission_edges: Vec<&J> =
        data.g("edges").items().iter().filter(|e| e.g("kind").as_str() == Some("supplies_terms")).collect();
    assert_eq!(admission_edges.len(), summary.supplies_terms_edges);
    for e in admission_edges {
        let from = e.g("from").as_str().unwrap();
        let to = e.g("to").as_str().unwrap();
        assert_eq!(nodes[from].g("bucket").as_str(), Some("OWED"));
        assert!(
            nodes[to].g("holds_on").items().iter().any(|term| terms.g(term.as_str().unwrap()).as_str() == Some(from)),
            "{from} supplies no declared term to {to}"
        );
    }
}

#[test]
fn disconnected_bridge_node_deletion_fails_and_recovers() {
    break_and_recover(
        |d| {
            let idx = nodes(d).iter().position(|n| n.g("id").as_str() == Some("OWE-05")).unwrap();
            let removed = nodes(d).remove(idx);
            let catalog = d.get_mut("terms_catalog").unwrap();
            let owned: Vec<String> =
                catalog.members().iter().filter(|(_, p)| p.as_str() == Some("OWE-05")).map(|(k, _)| k.clone()).collect();
            let entries: Vec<(String, J)> = owned.iter().map(|k| (k.clone(), catalog.remove(k).unwrap())).collect();
            (idx, removed, entries)
        },
        |d, (idx, removed, entries)| {
            nodes(d).insert(idx, removed);
            for (k, v) in entries {
                d.get_mut("terms_catalog").unwrap().set(&k, v);
            }
        },
        &["Bucket count mismatch for OWED: declared=2691, actual=2690"],
    );
}

#[test]
fn substrate_admission_token_removal_fails_and_recovers() {
    break_and_recover(
        |d| d.get_mut("terms_catalog").unwrap().remove("S0_lean_core_host").unwrap(),
        |d, saved| d.get_mut("terms_catalog").unwrap().set("S0_lean_core_host", saved),
        &["Node OWE-01 declares defines_terms entry 'S0_lean_core_host' not mapped to OWE-01 in terms_catalog"],
    );
}
