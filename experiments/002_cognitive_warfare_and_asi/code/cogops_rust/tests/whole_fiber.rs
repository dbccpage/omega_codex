use inquiry_boundary::whole_fiber::whole_fiber_acceptance;

#[test]
fn accepts_the_union_of_all_sound_rules_in_small_models() {
    for reports in 0..27 {
        let labels = [reports % 3, reports / 3 % 3, reports / 9];
        for facts in 0..8 {
            let correct = |state: usize| (facts & (1 << state)) != 0;
            let accept = whole_fiber_acceptance(
                labels
                    .into_iter()
                    .enumerate()
                    .map(|(state, label)| (label, correct(state))),
            );
            let mut union = 0;
            for mask in 0..8 {
                if labels
                    .iter()
                    .enumerate()
                    .all(|(state, &label)| mask & (1 << label) == 0 || correct(state))
                {
                    union |= mask;
                }
            }
            for label in 0..3 {
                assert_eq!(accept(&label), union & (1 << label) != 0);
            }
        }
    }
}

#[test]
fn accepts_absent_reports_and_refuses_mixed_fibers() {
    let accept = whole_fiber_acceptance([("mixed", true), ("mixed", false), ("good", true)]);
    assert!(accept(&"absent"));
    assert!(accept(&"good"));
    assert!(!accept(&"mixed"));
    assert!(whole_fiber_acceptance(std::iter::empty::<(u8, bool)>())(&0));
}
