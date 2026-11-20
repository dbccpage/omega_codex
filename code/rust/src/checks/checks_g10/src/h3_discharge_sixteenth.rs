//! Finite census calls for the sixteenth carrying check.
//!
//! Pin `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Each function calls `crate::h3_close_sixteenth::carrying_census` and returns that census.
//! `census_bound_three` uses arguments 3, 5, and 2.
//! `census_one_term` uses arguments 1, 2, and 2.
//! Neither returned census is the open carrying-criterion wording OWE-26.
//! This file does not substitute a literal for the census fields.

use crate::h3_close_sixteenth::Census;

pub fn census_bound_three() -> Census {
    crate::h3_close_sixteenth::carrying_census(3, 5, 2)
}

pub fn census_one_term() -> Census {
    crate::h3_close_sixteenth::carrying_census(1, 2, 2)
}
