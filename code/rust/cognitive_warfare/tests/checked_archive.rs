use inquiry_boundary::checked_archive::{append_checked, recall_checked};

#[test]
fn matching_rows_keep_order_and_multiplicity() {
    let old = [("a", 1), ("b", 2)];
    let fresh = [("a", 1), ("c", 3), ("a", 1)];
    assert_eq!(
        append_checked(&old, &fresh),
        Some([old.as_slice(), &fresh].concat())
    );
}

#[test]
fn a_conflict_in_either_input_or_across_inputs_refuses_append() {
    let conflict = [("a", 1), ("a", 2)];
    assert_eq!(append_checked(&conflict, &[]), None);
    assert_eq!(append_checked(&[], &conflict), None);
    assert_eq!(append_checked(&[conflict[0]], &[conflict[1]]), None);
}

#[test]
fn recall_is_local_to_the_requested_label_and_requires_coverage() {
    let rows = [("a", 1), ("b", 1), ("b", 2)];
    assert_eq!(recall_checked(&rows, &"a", &1), Some(&1));
    assert_eq!(recall_checked(&rows, &"a", &2), None);
    assert_eq!(recall_checked(&rows, &"b", &1), None);
    assert_eq!(recall_checked(&rows, &"c", &1), None);
    assert_eq!(recall_checked(&[], &"a", &1), None);
}

#[test]
fn exhaustive_boolean_archives_match_the_declarative_contracts() {
    for length in 0..=5 {
        for code in 0..4_usize.pow(length as u32) {
            let rows: Vec<_> = (0..length)
                .map(|index| {
                    let bits = code >> (2 * index);
                    (bits & 1 != 0, bits & 2 != 0)
                })
                .collect();
            let compatible = rows
                .iter()
                .all(|(left, x)| rows.iter().all(|(right, y)| left != right || x == y));
            for split in 0..=length {
                assert_eq!(
                    append_checked(&rows[..split], &rows[split..]),
                    compatible.then(|| rows.clone())
                );
            }
            for label in [false, true] {
                for candidate in [false, true] {
                    let covered = rows.contains(&(label, candidate));
                    let agrees = rows.iter().all(|&(k, v)| k != label || v == candidate);
                    assert_eq!(
                        recall_checked(&rows, &label, &candidate),
                        (covered && agrees).then_some(&candidate)
                    );
                }
            }
        }
    }
}
