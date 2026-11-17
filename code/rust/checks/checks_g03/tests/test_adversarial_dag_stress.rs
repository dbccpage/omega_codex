//! Adversarial stress tests of the DAG validator: each mutation of the canonical DAG must be
//! refused with the stated reason, and after the revert the data must validate and be equal
//! to the canonical data again.
//!
//! 1. Cycles across three or more layers.
//! 2. Cross-bucket cycles (DERIVED and OWED, a 3-cycle inside IMAGINED) and the ordering
//!    rule that fires before the cycle check.
//! 3. Self-loops on DERIVED, OWED and IMAGINED nodes.
//! 4. Admission edge tampering: duplicate edges, swapped providers, dropped tokens.
//! 5. Census counter tampering.
//! 6. The file on disk is not changed by any of this.

mod common;

use checks_g03::pyjson::J;
use codex_check_common::sha256_file;
use common::*;

fn stress<S>(mutate: impl FnOnce(&mut J) -> S, revert: impl FnOnce(&mut J, S), expect: &[&str]) {
    let data = break_and_recover(mutate, revert, expect);
    assert!(data == canonical(), "the revert did not restore the canonical data");
}

fn stress_edges(new_edges: Vec<J>, expect: &[&str]) {
    let n = new_edges.len();
    stress(
        |d| edges(d).extend(new_edges),
        |d, ()| {
            for _ in 0..n {
                edges(d).pop();
            }
        },
        expect,
    );
}

const CYCLE: &str = "Cycle detected in derivation DAG involving nodes:";

// --- cycles across layers ---------------------------------------------------------------

#[test]
fn cycle_across_three_layers_fails_and_recovers() {
    // Layer 1 (DER-01) -> Layer 4 (DER-53) -> Layer 6 (DER-75) -> Layer 1
    stress_edges(
        vec![edge("DER-75", "DER-01", "derives", "Adversarial 3-layer cycle back-edge from Layer 6 to Layer 1.")],
        &[CYCLE, "DER-01", "DER-75"],
    );
}

#[test]
fn cycle_across_four_layers_fails_and_recovers() {
    stress_edges(
        vec![edge("DER-49", "DER-01", "derives", "Adversarial 4-layer cycle back-edge from DER-49 to DER-01.")],
        &[CYCLE, "DER-01", "DER-49"],
    );
}

#[test]
fn deep_six_node_cycle_fails_and_recovers() {
    // DER-01 -> DER-02 -> DER-04 -> DER-06 -> DER-12 -> DER-49 -> DER-01
    stress_edges(
        vec![edge("DER-49", "DER-01", "derives", "Adversarial deep 6-node cycle back-edge.")],
        &[CYCLE, "DER-01", "DER-02", "DER-12", "DER-49"],
    );
}

// --- cross-bucket cycles ----------------------------------------------------------------

#[test]
fn two_node_cross_bucket_cycle_owed_derived_fails() {
    stress_edges(
        vec![edge("DER-01", "OWE-01", "motivates_bridge", "Adversarial cross-bucket back-edge from DERIVED to OWED provider.")],
        &[CYCLE, "DER-01", "OWE-01"],
    );
}

#[test]
fn multi_hop_cross_bucket_cycle_fails() {
    // OWE-03 -> DER-01 -> DER-12 -> OWE-12 -> OWE-03
    stress_edges(
        vec![edge("OWE-12", "OWE-03", "motivates_bridge", "Adversarial cross-bucket cycle link between bridge nodes.")],
        &[CYCLE, "DER-12", "OWE-03", "OWE-12"],
    );
}

#[test]
fn epistemic_ordering_preempts_imagined_cycle() {
    stress_edges(
        vec![edge("IMG-01", "DER-75", "derives", "Adversarial illegal dependence of DERIVED on IMAGINED.")],
        &["Epistemic ordering violation: DERIVED node DER-75 cannot depend on IMAGINED node IMG-01"],
    );
}

#[test]
fn three_node_cycle_within_imagined_bucket_fails() {
    stress_edges(
        vec![
            edge("IMG-01", "IMG-02", "extends_to", "Link 1."),
            edge("IMG-02", "IMG-03", "extends_to", "Link 2."),
            edge("IMG-03", "IMG-01", "extends_to", "Link 3."),
        ],
        &[CYCLE, "IMG-01", "IMG-02", "IMG-03"],
    );
}

// --- self-loops -------------------------------------------------------------------------

#[test]
fn self_loop_on_derived_node_fails() {
    stress_edges(vec![edge("DER-57", "DER-57", "derives", "Self-loop on DER-57.")], &["Self-loop on node 'DER-57' is forbidden"]);
}

#[test]
fn self_loop_on_owed_node_fails() {
    stress_edges(
        vec![edge("OWE-01", "OWE-01", "motivates_bridge", "Self-loop on OWE-01.")],
        &["Self-loop on node 'OWE-01' is forbidden"],
    );
}

#[test]
fn self_loop_on_imagined_node_fails() {
    stress_edges(vec![edge("IMG-05", "IMG-05", "extends_to", "Self-loop on IMG-05.")], &["Self-loop on node 'IMG-05' is forbidden"]);
}

// --- admission tampering ----------------------------------------------------------------

#[test]
fn duplicate_requires_admission_edge_fails() {
    stress_edges(
        vec![edge("OWE-01", "DER-01", "requires_admission", "Duplicate requires_admission edge.")],
        &["Duplicate edge ('OWE-01', 'DER-01')"],
    );
}

#[test]
fn duplicate_derives_edge_fails() {
    stress_edges(vec![edge("DER-01", "DER-02", "derives", "Duplicate derives edge.")], &["Duplicate edge ('DER-01', 'DER-02')"]);
}

const S1: &str = "S1_off_diagonal_pair_witness";
const S2: &str = "S2_symmetric_closure";

fn catalog(d: &mut J) -> &mut J {
    d.get_mut("admissions_catalog").unwrap()
}

#[test]
fn swap_provider_nodes_in_catalog_fails() {
    stress(
        |d| {
            let saved = (catalog(d).g(S1).clone(), catalog(d).g(S2).clone());
            catalog(d).set(S1, J::s("OWE-03"));
            catalog(d).set(S2, J::s("OWE-02"));
            saved
        },
        |d, (s1, s2)| {
            catalog(d).set(S1, s1);
            catalog(d).set(S2, s2);
        },
        &["Admission 'S1_off_diagonal_pair_witness' mapped to 'OWE-03' in admissions_catalog is not listed in OWE-03.defines_admissions"],
    );
}

#[test]
fn swap_providers_in_both_catalog_and_defines_fails_downstream_edges() {
    let rest = ["S3_endomorphism_composition", "S4_retention_state_bit", "S5_additive_cost_target"];
    let with = |first: &str| J::strs(&[&[first], &rest[..]].concat());
    stress(
        |d| {
            catalog(d).set(S1, J::s("OWE-03"));
            catalog(d).set(S2, J::s("OWE-02"));
            node(d, "OWE-02").set("defines_admissions", J::strs(&[S2]));
            node(d, "OWE-03").set("defines_admissions", with(S1));
        },
        |d, ()| {
            catalog(d).set(S1, J::s("OWE-02"));
            catalog(d).set(S2, J::s("OWE-03"));
            node(d, "OWE-02").set("defines_admissions", J::strs(&[S1]));
            node(d, "OWE-03").set("defines_admissions", with(S2));
        },
        &["Node OWE-02 is missing required 'requires_admission' edge(s) from OWED provider(s): ['OWE-03']"],
    );
}

#[test]
fn partial_bridge_debt_token_drop_on_multi_debt_node_fails() {
    // DER-23 requires OWE-07 and OWE-13; the OWE-07 token is dropped while its edge remains
    let token = "operational_witness_acquisition_invocation_admission";
    stress(
        |d| {
            let admissions = list(node(d, "DER-23"), "unpriced_inputs_or_admissions");
            let saved = admissions.clone();
            admissions.retain(|a| a.as_str() != Some(token));
            saved
        },
        |d, saved| node(d, "DER-23").set("unpriced_inputs_or_admissions", J::Arr(saved)),
        &["Node DER-23 has 'requires_admission' edge(s) from ['OWE-07'] not matching its declared unpriced_inputs_or_admissions"],
    );
}

#[test]
fn stealth_debt_stripping_on_conditional_derivation_fails() {
    // the OWE-12 token and its edge are both stripped from DER-12
    let token = "wdp_ch01_d03_full_represented_world_bridge_admission";
    stress(
        |d| {
            list(node(d, "DER-12"), "unpriced_inputs_or_admissions").retain(|a| a.as_str() != Some(token));
            pop_edge(d, "OWE-12", "DER-12")
        },
        |d, (idx, e)| {
            edges(d).insert(idx, e);
            list(node(d, "DER-12"), "unpriced_inputs_or_admissions").push(J::s(token));
        },
        &["DERIVED_CONDITIONALLY node DER-12 must depend on at least one OWED OPEN_PROOF_OBLIGATION bridge node"],
    );
}

// --- census and status ------------------------------------------------------------------

fn tamper_bucket_count(bucket: &'static str, value: i64, expect: &str) {
    let count = |d: &mut J| d.get_mut("buckets").unwrap().get_mut(bucket).unwrap().g("count").clone();
    let set = |d: &mut J, v: J| d.get_mut("buckets").unwrap().get_mut(bucket).unwrap().set("count", v);
    stress(
        |d| {
            let saved = count(d);
            set(d, J::int(value));
            saved
        },
        |d, saved| set(d, saved),
        &[expect],
    );
}

#[test]
fn owed_bucket_count_tampering_fails() {
    tamper_bucket_count("OWED", 11, "Bucket count mismatch for OWED: declared=11, actual=2529");
}

#[test]
fn imagined_bucket_count_tampering_fails() {
    tamper_bucket_count("IMAGINED", 9, "Bucket count mismatch for IMAGINED: declared=9, actual=10");
}

#[test]
fn lean_inventory_theorems_checked_tampering_fails() {
    fn first(d: &mut J) -> &mut J {
        &mut list(d, "lean_inventory")[0]
    }
    stress(
        |d| {
            let saved = first(d).g("theorems_checked").clone();
            first(d).set("theorems_checked", J::int(999));
            saved
        },
        |d, saved| first(d).set("theorems_checked", saved),
        &["Theorem count mismatch for ", ": inventory=999, receipt="],
    );
}

// --- harness integrity ------------------------------------------------------------------

#[test]
fn disk_file_is_not_changed_by_validation_of_mutated_copies() {
    let before = sha256_file(DAG_REL).unwrap();
    stress_edges(vec![edge("DER-57", "DER-57", "derives", "Self-loop on DER-57.")], &["Self-loop"]);
    assert_eq!(sha256_file(DAG_REL).unwrap(), before);
}

#[test]
fn a_mutated_copy_does_not_leak_into_a_fresh_read() {
    let mut data = canonical();
    nodes(&mut data)[0].set("title", J::s("Corrupted title"));
    let fresh = canonical();
    assert!(data != fresh);
    assert_ne!(fresh.g("nodes").items()[0].g("title").as_str(), Some("Corrupted title"));
}
