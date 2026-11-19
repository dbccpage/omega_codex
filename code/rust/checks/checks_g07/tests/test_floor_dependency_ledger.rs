//! Integration checks for `DER-12101` and `DER-12102`
//! (`WitnessedDifference.FloorDependencyLedger` and the elaborated-Expr floor census).

use codex_check_common::{read_json, repo_path};
use omega_codex_kernels::spine::floor_dependency_ledger::{
    all_fin3_maps, check_at_most_one_closure, is_equivariant_partner_selector_fin3,
    is_free_involution_fin3, row_within_constructive_ceiling, ClosedFormer, ModuleDependencyRow,
};
use std::collections::BTreeSet;

const CENSUS_REL: &str = "dag/derivations/06_wdp/floor_dependency_ledger/elaborated_expr_census.json";

#[test]
fn closed_former_preserves_at_most_one_and_opens_at_two_atoms() {
    assert!(check_at_most_one_closure(&[0]));
    assert!(check_at_most_one_closure(&[1]));
    assert!(check_at_most_one_closure(&[0, 1, 1]));

    // Negative control: once a 2-element atom is supplied, ClosedFormer builds arbitrary powers 2^(2^k).
    assert!(!check_at_most_one_closure(&[2]));
    let two = ClosedFormer::Atom(0);
    let four = ClosedFormer::Prod(Box::new(two.clone()), Box::new(two.clone()));
    let sixteen = ClosedFormer::Arrow(Box::new(two), Box::new(four));
    assert_eq!(sixteen.cardinality(&[2]), 16);

    // ProofLift collapses every inhabited proposition to 1 point (`plift_atMostOne`).
    assert_eq!(ClosedFormer::ProofLift(false).cardinality(&[2]), 0);
    assert_eq!(ClosedFormer::ProofLift(true).cardinality(&[2]), 1);
}

#[test]
fn fin3_has_partner_relation_and_zero_free_involutions_or_equivariant_selectors() {
    let maps = all_fin3_maps();
    assert_eq!(maps.len(), 27);
    assert_eq!(maps.iter().filter(|f| is_free_involution_fin3(f)).count(), 0);
    assert_eq!(
        maps.iter()
            .filter(|f| is_equivariant_partner_selector_fin3(f))
            .count(),
        0
    );

    // Positive control on 2 points: swap [1, 0] IS a free involution and equivariant selector.
    let swap2 = [1usize, 0];
    assert!((0..2).all(|x| swap2[swap2[x]] == x && swap2[x] != x));

    // Out-of-range array entries (>= 3) return false cleanly without indexing panic.
    assert!(!is_free_involution_fin3(&[3, 0, 0]));
    assert!(!is_equivariant_partner_selector_fin3(&[3, 0, 1]));
}

#[test]
fn elaborated_expr_floor_census_verifies_der_401_and_der_800_series() {
    assert!(repo_path(CENSUS_REL).is_file(), "missing {CENSUS_REL}");
    let doc = read_json(CENSUS_REL).expect("valid JSON census");
    assert_eq!(
        doc["schema"],
        "omega_codex.floor_dependency_ledger.elaborated_expr_census/1"
    );
    let mods = doc["modules"].as_array().expect("modules array");
    assert_eq!(mods.len(), 7);

    let mut seen_ids = BTreeSet::new();
    for m in mods {
        let row = ModuleDependencyRow {
            node_id: m["node_id"].as_str().unwrap().to_string(),
            lean_module: m["lean_module"].as_str().unwrap().to_string(),
            constants_scanned: m["constants_scanned"].as_u64().unwrap() as usize,
            theorems_scanned: m["theorems_scanned"].as_u64().unwrap() as usize,
            uses_prop_sort: m["uses_prop_sort"].as_bool().unwrap(),
            uses_eq: m["uses_eq"].as_bool().unwrap(),
            uses_forall_arrow: m["uses_forall_arrow"].as_bool().unwrap(),
            uses_quot: m["uses_quot"].as_bool().unwrap(),
            axioms_collected: m["axioms_collected"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_string())
                .collect(),
            inductive_families: m["inductive_families"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_string())
                .collect(),
            external_modules_referenced: m["external_modules_referenced"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_string())
                .collect(),
        };
        assert!(
            row_within_constructive_ceiling(&row),
            "unexpected axioms or empty module in {row:?}"
        );
        assert!(row.uses_forall_arrow, "every module uses forallE: {}", row.node_id);
        if row.node_id == "DER-401" || row.node_id == "DER-800" || row.node_id == "DER-12102" {
            assert!(row.uses_prop_sort);
            assert!(row.uses_eq);
            assert!(row.uses_quot);
            assert!(row.inductive_families.contains("Bool"));
        }
        seen_ids.insert(row.node_id);
    }

    let expected: BTreeSet<String> = [
        "DER-401",
        "DER-800",
        "DER-801",
        "DER-802",
        "DER-803",
        "DER-804",
        "DER-12102",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    assert_eq!(seen_ids, expected);
}

#[test]
fn closed_former_rejects_overflow_and_mismatched_fibres() {
    let panics = |f: fn()| std::panic::catch_unwind(f).is_err();
    assert!(panics(|| {
        let big = ClosedFormer::Prod(Box::new(ClosedFormer::Atom(0)), Box::new(ClosedFormer::Atom(1)));
        let _ = big.cardinality(&[usize::MAX, 2]);
    }));
    assert!(panics(|| {
        let bad_sigma = ClosedFormer::Sigma(Box::new(ClosedFormer::Atom(0)), vec![1]);
        let _ = bad_sigma.cardinality(&[2]);
    }));
    assert!(panics(|| {
        let bad_pi = ClosedFormer::Pi(Box::new(ClosedFormer::Atom(0)), vec![1, 2, 3]);
        let _ = bad_pi.cardinality(&[2]);
    }));
}
