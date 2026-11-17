//! Calls `checks_g10::h3_discharge_twentythird`.
//! The src module is loaded here. `lib.rs` is not edited.

#[path = "../src/h3_discharge_twentythird.rs"]
pub mod h3_discharge_twentythird;

mod checks_g10 {
    pub use super::h3_discharge_twentythird;
}

#[test]
fn h3_discharge_twentythird_example() {
    assert!(checks_g10::h3_discharge_twentythird::checks());
    assert_eq!(checks_g10::h3_discharge_twentythird::claim_triple(), (1, -1, 0));
    assert_eq!(checks_g10::h3_discharge_twentythird::shift_sum(0, 0), 2);
    assert_eq!(checks_g10::h3_discharge_twentythird::least_shift_box(3), 2);
    assert_eq!(checks_g10::h3_discharge_twentythird::cost_on(0, 0), 5);
    assert!(!checks_g10::h3_discharge_twentythird::owed_translation_stated());
    assert!(checks_g10::h3_discharge_twentythird::record_and_reach());
    assert_eq!(
        checks_g10::h3_discharge_twentythird::cost_on(0, 0),
        3 + checks_g10::h3_discharge_twentythird::shift_sum(0, 0)
    );
    assert!(
        checks_g10::h3_discharge_twentythird::shift_sum(0, 0)
            <= checks_g10::h3_discharge_twentythird::shift_sum(1, 0)
    );
    assert!(checks_g10::h3_discharge_twentythird::reach23(0, 0));
    assert!(checks_g10::h3_discharge_twentythird::reach23(0, 2));
    assert!(checks_g10::h3_discharge_twentythird::reach23(2, 3));
    assert!(!checks_g10::h3_discharge_twentythird::reach23(2, 0));
    assert_eq!(
        checks_g10::h3_discharge_twentythird::reach23(2, 0),
        checks_g10::h3_discharge_twentythird::reach23_criterion(2, 0)
    );
}
