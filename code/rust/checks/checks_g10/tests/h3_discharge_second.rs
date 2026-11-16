//! Discharge call for the second seed.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/second/reach.py`, `code/second/cost.py`,
//! `lean4/Second/Rename.lean`, `lean4/Second/Cost.lean`.
//!
//! The bound-3 pair search lives in `checks_g10::h3_close_base_second`,
//! called from `discharge_second`. This file calls that discharge and the one-edge swap.

#[test]
fn discharge_second_swap_rename() {
    checks_g10::h3_discharge_second::discharge_second();
    assert!(checks_g10::h3_discharge_second::swap_rename_preserves_one_edge());
    assert!(checks_g10::h3_discharge_second::fewest_changes_on_step());
    assert!(checks_g10::h3_discharge_second::split_mono_on_step());
    assert!(checks_g10::h3_discharge_second::rename_keeps_formula());
}
