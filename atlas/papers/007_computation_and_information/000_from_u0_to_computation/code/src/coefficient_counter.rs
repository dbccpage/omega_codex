fn table(terms: &[(i32, i32)], period: i32) -> Vec<i32> {
    let mut buckets = vec![0; period as usize];
    for &(exponent, weight) in terms {
        buckets[exponent.rem_euclid(period) as usize] += weight;
    }
    buckets
}

#[test]
fn each_target_has_its_own_threshold() {
    for span in 0..=12i32 {
        for width in 0..=6 {
            let period = 1 << width;
            let mut every_target_isolated = true;
            for target in -span..=span {
                let original = table(&[(target, 1)], period);
                let indistinguishable = (-span..=span)
                    .any(|i| i != target && table(&[(i, 1)], period) == original);
                assert_eq!(!indistinguishable, period > span + target.abs());
                every_target_isolated &= !indistinguishable;
            }
            assert_eq!(every_target_isolated, period > 2 * span);
        }
    }
}

#[test]
fn signed_cancellation_and_boundary_alias() {
    let merged = table(&[(-3, 7), (1, -7), (0, -2)], 4);
    assert_eq!(merged, table(&[(0, -2)], 4));
    assert_eq!(merged[0], -2);
    assert_eq!(table(&[(4, 1)], 4), table(&[(0, 1)], 4));
}

#[test]
fn agreeing_decisions_can_hide_a_counting_error() {
    fn accepted(mask: u32) -> bool {
        (mask & 3 != 0) && (mask & 12 != 0)
    }
    let occurring = (0..16).filter(|&x| accepted(x)).count();
    let declared = (0..32).filter(|&x| accepted(x)).count();
    assert_eq!((occurring, declared), (9, 18));
    assert_eq!(occurring > 0, declared > 0);
}
