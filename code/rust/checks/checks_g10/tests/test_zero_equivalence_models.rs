//! Finite regression cases for the zero-equivalence tables, including
//! deliberately corrupted tables. Ported from `tests/test_zero_equivalence_models.py`.

use checks_g10::zero_equivalence_models::{check_fixture, classify, fixtures, report, Table};
use std::collections::BTreeSet;

fn table(rows: &[&[i64]]) -> Table {
    rows.iter().map(|r| r.to_vec()).collect()
}

#[test]
fn all_four_declared_cases() {
    let expected = [(1, true, 2), (1, false, 2), (2, true, 2), (2, false, 5)];
    let all = fixtures();
    assert_eq!(all.len(), expected.len());
    for (fixture, want) in all.iter().zip(expected) {
        let checked = check_fixture(fixture.name, None, None).unwrap();
        assert_eq!((checked.classes, checked.exact_descends, checked.candidate_equivalences), want, "{}", fixture.name);
        assert!(checked.zero_status_descends, "{}", fixture.name);
    }
}

#[test]
fn changed_zero_criterion_is_rejected() {
    assert!(check_fixture("rich", None, Some(&BTreeSet::from([0, 1, 2]))).is_err());
}

#[test]
fn changed_exact_values_are_rejected() {
    assert!(check_fixture("nonconstantAllZero", Some(&table(&[&[0, 0], &[0, 0]])), None).is_err());
    assert!(check_fixture("rich", Some(&table(&[&[0, 0, 2], &[0, 0, 2], &[2, 2, 0]])), None).is_err());
}

#[test]
fn broken_equivalence_law_is_rejected() {
    assert_eq!(
        check_fixture("binary", Some(&table(&[&[1, 1], &[1, 0]])), None),
        Err("Zero-status is not an equivalence".to_string())
    );
}

#[test]
fn empty_and_singleton_are_distinct() {
    let zeros = BTreeSet::from([0]);
    assert_eq!(classify(&table(&[]), &zeros).unwrap().classes, 0);
    assert_eq!(classify(&table(&[&[0]]), &zeros).unwrap().classes, 1);
}

#[test]
fn bijective_relabeling_preserves_each_case() {
    for fixture in fixtures() {
        let n = fixture.table.len();
        let renamed: Table = (0..n).rev().map(|x| (0..n).rev().map(|y| fixture.table[x][y]).collect()).collect();
        assert_eq!(classify(&fixture.table, &fixture.zeros), classify(&renamed, &fixture.zeros), "{}", fixture.name);
    }
}

/// The printed report keeps the declared case order and the key order.
#[test]
fn report_layout() {
    let text = report().unwrap().dumps_indent2();
    let first = "{\n  \"constantAllZero\": {\n    \"classes\": 1,\n    \"exact_descends\": true,\n    \"zero_status_descends\": true,\n    \"candidate_equivalences\": 2\n  },";
    assert!(text.starts_with(first), "{text}");
    let order: Vec<usize> = fixtures().iter().map(|f| text.find(&format!("\"{}\"", f.name)).unwrap()).collect();
    assert!(order.windows(2).all(|w| w[0] < w[1]));
}
