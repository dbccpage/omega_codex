//! Discharge call for the base seed.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/xry/orbits.py`, `code/xry/explore.py`, `code/xry/cost.py`,
//! `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`.
//!
//! The census and the exploration live in `checks_g10::h3_close_base_second`,
//! called from `discharge_base`. This file calls that discharge and the three-orbit table.

#[test]
fn discharge_base_answer_table() {
    checks_g10::h3_discharge_base::discharge_base();
    assert!(checks_g10::h3_discharge_base::base_answer_table());
}
