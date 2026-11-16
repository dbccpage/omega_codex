//! Sixth discharge check.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `paper/sixth/claim_ledger.md`, `lean4/Sixth/Cost.lean`, `code/sixth/cost.py`.

#[test]
fn h3_discharge_sixth_gap() {
    let (steps, fifth, differ) = checks_g10::h3_discharge_sixth::sixth_merged_loop_gap();
    assert_eq!(steps, 1);
    assert!(differ);
    assert_ne!(fifth, steps);
}
