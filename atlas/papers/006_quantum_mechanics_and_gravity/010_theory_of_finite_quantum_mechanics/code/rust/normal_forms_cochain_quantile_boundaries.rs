//! Replay of tests/test_quantile_boundaries.py: exact float interval
//! membership through insertion, deletion, and rebalancing.
//!
//! The Python test edits rows with ad hoc SQL; here the same rows of the
//! in-memory store are edited directly.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/tests/cochain_quantile_boundaries.rs.
//! AuthorityEffect: None.
//!
//! The source drives these steps through `NormalFormsEvaluator`, which is not
//! copied here; each call is made on a `NormalFormsStore` with the function the
//! evaluator method delegates to, so the replayed trace is the same.

use theory_of_finite_qm::qm::normal_forms::cochain::{
    apply_sales_cdc, quantile_cochain_remove, verify_quantile_cochain_invariants, BucketSettings, CdcOptions,
    NormalFormsStore, SalesCdcEvent,
};
use std::collections::BTreeMap;

fn assert_membership(store: &NormalFormsStore, values: &[f64]) {
    let buckets = &store.region_quantile_cochain;
    assert_eq!(buckets.iter().map(|b| b.count).sum::<i64>(), values.len() as i64);
    for b in buckets {
        let inside = values.iter().filter(|&&a| b.lower_bound <= a && a < b.upper_bound).count();
        assert_eq!(b.count, inside as i64, "bucket [{}, {})", b.lower_bound, b.upper_bound);
    }
    for &a in values {
        let holders = buckets.iter().filter(|b| b.lower_bound <= a && a < b.upper_bound).count();
        assert_eq!(holders, 1, "value {a} must lie in exactly one bucket");
    }
    assert_eq!(verify_quantile_cochain_invariants(store, None), (true, vec![]));
}

fn adjacent_floats_case(width: f64, reverse: bool, dynamic: bool) {
    let mut values = Vec::new();
    for bnd in [-width, 0.0, width / 2.0, width] {
        values.extend([bnd.next_down(), bnd, bnd.next_up()]);
    }
    if reverse {
        values.reverse();
    }
    let options = CdcOptions {
        maintain_cochain: true,
        dynamic_buckets: dynamic,
        buckets: BucketSettings { bucket_width: width, split_threshold: 2, merge_threshold: 1, min_bucket_width: width / 8.0 },
    };
    let mut ev = NormalFormsStore::new();
    let mut retained: BTreeMap<i64, f64> = BTreeMap::new();
    for (key, &value) in values.iter().enumerate() {
        let key = key as i64;
        apply_sales_cdc(&mut ev, &SalesCdcEvent::insert(key, "North", value), &options).unwrap();
        retained.insert(key, value);
        assert_membership(&ev, &retained.values().copied().collect::<Vec<_>>());
    }
    // Remove every other occurrence first to leave holes, forcing merges
    // under dynamic rebalancing rather than only emptying adjacent cells.
    let order: Vec<usize> = (0..values.len()).step_by(2).chain((1..values.len()).step_by(2)).collect();
    for key in order {
        let key = key as i64;
        apply_sales_cdc(&mut ev, &SalesCdcEvent::delete(key), &options).unwrap();
        retained.remove(&key);
        assert_membership(&ev, &retained.values().copied().collect::<Vec<_>>());
    }
    assert!(ev.region_quantile_cochain.is_empty());
}

#[test]
fn adjacent_floats_survive_insert_split_merge_and_removal() {
    let mut cases = 0;
    for width in [20.0, 0.1, 1e-14] {
        for reverse in [false, true] {
            for dynamic in [false, true] {
                adjacent_floats_case(width, reverse, dynamic);
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 12);
}

#[test]
fn remove_never_uses_bucket_identifier_as_interval_membership() {
    let options = CdcOptions {
        buckets: BucketSettings { bucket_width: 20.0, ..BucketSettings::default() },
        ..CdcOptions::default()
    };
    let mut ev = NormalFormsStore::new();
    apply_sales_cdc(&mut ev, &SalesCdcEvent::insert(1, "North", 20.0), &options).unwrap();
    // Python: [('North', 1, 20.0, 40.0, 1)]
    let row = &ev.region_quantile_cochain[0];
    assert_eq!((row.bucket_id, row.lower_bound, row.upper_bound, row.count), (1, 20.0, 40.0, 1));
    for b in ev.region_quantile_cochain.iter_mut() {
        b.bucket_id = 0;
    }
    quantile_cochain_remove(&mut ev, "North", 10.0);
    assert_membership(&ev, &[20.0]);
}

#[test]
fn invariant_checker_rejects_a_tolerance_shifted_bucket() {
    let options = CdcOptions {
        buckets: BucketSettings { bucket_width: 20.0, ..BucketSettings::default() },
        ..CdcOptions::default()
    };
    let mut ev = NormalFormsStore::new();
    apply_sales_cdc(&mut ev, &SalesCdcEvent::insert(1, "North", 19.9999999999995), &options).unwrap();
    for b in ev.region_quantile_cochain.iter_mut() {
        b.lower_bound = 20.0;
        b.upper_bound = 40.0;
    }
    let (ok, violations) = verify_quantile_cochain_invariants(&ev, None);
    assert!(!ok);
    assert!(violations.iter().any(|v| v.contains("actual base_sales rows=0")));
    // Python: ["Region 'North' bucket 0 [20.0, 40.0) count=1 != actual base_sales rows=0"]
    assert_eq!(violations, vec!["Region 'North' bucket 0 [20.0, 40.0) count=1 != actual base_sales rows=0".to_string()]);
}
