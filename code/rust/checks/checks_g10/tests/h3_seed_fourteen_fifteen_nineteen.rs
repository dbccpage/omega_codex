//! Fourteenth, fifteenth, and nineteenth finite checks.
//!
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! The walks live in `checks_g10::h3_close_fourteen`. This file only calls them.
//! Bounds: fourteenth and fifteenth, 2 terms and 5 rounds; nineteenth, 3 terms and 12 rounds.
//! A pass is not a proof of the Lean theorems. The lengths 68 and 19 are the
//! walks' result counts, not a closed form (nineteenth O1 stays open).

use checks_g10::h3_close_fourteen;

#[test]
fn fourteenth_tagged_census_bound2_rounds5() {
    h3_close_fourteen::fourteenth_tagged_census_bound2_rounds5();
}

#[test]
fn fifteenth_tagged_census_bound2_rounds5() {
    h3_close_fourteen::fifteenth_tagged_census_bound2_rounds5();
}

#[test]
fn nineteenth_one_pair_census_bound3_rounds12() {
    h3_close_fourteen::nineteenth_one_pair_census_bound3_rounds12();
}
