//! Calls the seventh counted search.
//!
//! Pin `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `lean4/Seventh/Step.lean`, `lean4/Seventh/Cost.lean`,
//! `paper/seventh/claim_ledger.md`, `code/seventh/cost.py`.

#[test]
fn seventh_distance_from_empty() {
    assert_eq!(
        checks_g10::h3_discharge_seventh::seventh_distance(0, 0),
        Some(0)
    );
    assert_eq!(
        checks_g10::h3_discharge_seventh::seventh_distance(3, 0),
        Some(3)
    );
    assert_eq!(
        checks_g10::h3_discharge_seventh::seventh_distance(2, 5),
        Some(7)
    );
    assert_eq!(
        checks_g10::h3_discharge_seventh::seventh_distance(1, 1),
        Some(2)
    );
    assert_eq!(checks_g10::h3_discharge_seventh::seventh_distance(0, 2), None);
    assert_eq!(checks_g10::h3_discharge_seventh::seventh_distance(0, 6), None);
}

#[test]
fn seventh_distance_from_a_term() {
    assert_eq!(
        checks_g10::h3_discharge_seventh::seventh_distance_from(1, 0, 1, 3),
        Some(3)
    );
    assert_eq!(
        checks_g10::h3_discharge_seventh::seventh_distance_from(2, 0, 4, 1),
        Some(3)
    );
    assert_eq!(
        checks_g10::h3_discharge_seventh::seventh_distance_from(3, 0, 3, 0),
        Some(0)
    );
}
