use omega_codex_kernels::lggr_recovery::batch01::reports::{
    delta, delta2, phone_totals, PHONE,
};

#[test]
fn boolean_defects_stay_in_range_and_the_witnesses_separate() {
    for e1 in [false, true] {
        for e2 in [false, true] {
            for eg in [false, true] {
                let d = delta2(e1, e2, eg);
                assert!([-1, 0, 1].contains(&d));
            }
        }
    }
    assert_eq!(delta2(true, true, false), -1);
    assert_eq!(delta(false, false), 0);
    assert_eq!(delta2(true, false, true), 1);
    assert_eq!([-1, -1, -1].iter().sum::<i64>(), -3);
    assert_ne!([-1, -1, -1].iter().sum::<i64>().abs(), 1);
}

#[test]
fn archived_phone_sample_totals_and_a_changed_row_does_not() {
    assert_eq!(phone_totals(&PHONE), (1, 3, -2));
    let mut mutated = PHONE;
    mutated[0].2 = 0;
    assert_ne!(phone_totals(&mutated), (1, 3, -2));
    assert_eq!(phone_totals(&[]), (0, 0, 0));
}
