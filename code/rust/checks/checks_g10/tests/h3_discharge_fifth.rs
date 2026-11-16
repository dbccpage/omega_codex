//! Fifth discharge check.
//!
//! Sources: `paper/fifth/claim_ledger.md`, `lean4/Fifth/Cost.lean`,
//! `lean4/Fifth/Step.lean`, `code/fifth/cost.py`.

#[test]
fn fifth_discharge_public_fns() {
    assert!(checks_g10::h3_discharge_fifth::fifth_cleared_cost_gap());
    let expect = [1u32, 3, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24];
    for r in 0..=12u32 {
        assert_eq!(
            checks_g10::h3_discharge_fifth::fifth_two_term_round(r),
            expect[r as usize]
        );
    }
}
