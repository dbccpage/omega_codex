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

#[test]
fn bool_obstruction_and_anchor_costs() {
    use checks_g10::h3_discharge_base::{
        arb_and_bra_obstruction_holds, arb_only_obstruction_holds, cost_a_given_a, cost_b_given_b,
        lost_a_given_a, lost_b_given_b,
    };
    assert!(arb_only_obstruction_holds());
    assert!(arb_and_bra_obstruction_holds());
    assert_eq!(cost_a_given_a(), 3);
    assert_eq!(cost_b_given_b(), 4);
    assert_eq!(lost_a_given_a(), 0);
    assert_eq!(lost_b_given_b(), 0);
}
