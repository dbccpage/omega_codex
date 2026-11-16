//! Performed check for the third discharge.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Pin paths: `lean4/Third/Answers.lean`, `lean4/Third/Contain.lean`, `lean4/Third/Step.lean`,
//! `paper/third/claim_ledger.md`.

#[test]
fn discharge_third_runs() {
    checks_g10::h3_discharge_third::discharge_third();
}
