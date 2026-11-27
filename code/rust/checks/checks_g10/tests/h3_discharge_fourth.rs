//! Performed check for the fourth discharge.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Pin paths: `lean4/Fourth/Answers.lean`, `lean4/Fourth/Rename.lean`, `lean4/Fourth/State.lean`,
//! `lean4/Fourth/Step.lean`, `paper/fourth/claim_ledger.md`.

#[test]
fn discharge_fourth_runs() {
    checks_g10::h3_discharge_fourth::discharge_fourth();
}

#[test]
fn discharge_fourth_counts() {
    assert!(checks_g10::h3_discharge_fourth::paths_match_choose());
    assert!(checks_g10::h3_discharge_fourth::sum_pow_doubling_holds());
}
