//! Integration call of the nineteenth one-pair census.
//! `src/h3_discharge_nineteenth.rs` is the in-crate entry of the same call.
//! The length inside that census is `broad.depth.len()`, not a closed form.

#[test]
fn discharge_nineteenth_calls_one_pair_census() {
    checks_g10::h3_close_fourteen::nineteenth_one_pair_census_bound3_rounds12();
}
