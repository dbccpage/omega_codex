//! Calls `checks_g10::h3_discharge_twentysecond`.
//! The src module is loaded here. `lib.rs` is not edited.

#[path = "../src/h3_discharge_twentysecond.rs"]
pub mod h3_discharge_twentysecond;

mod checks_g10 {
    pub use super::h3_discharge_twentysecond;
}

#[test]
fn h3_discharge_twentysecond_example() {
    assert!(checks_g10::h3_discharge_twentysecond::checks());
    assert_eq!(
        checks_g10::h3_discharge_twentysecond::cost(
            2,
            &checks_g10::h3_discharge_twentysecond::example_excess()
        ),
        5
    );
    let rec = checks_g10::h3_discharge_twentysecond::record_of(
        2,
        &checks_g10::h3_discharge_twentysecond::example_excess(),
    );
    assert_eq!(rec.n, 2);
    assert_eq!(rec.pos_excess, 2);
    assert_eq!(rec.neg_excess, 1);
    assert_ne!(
        checks_g10::h3_discharge_twentysecond::cost(
            2,
            &checks_g10::h3_discharge_twentysecond::example_excess()
        ),
        checks_g10::h3_discharge_twentysecond::seventh_nm(
            2,
            checks_g10::h3_discharge_twentysecond::pos_count(
                &checks_g10::h3_discharge_twentysecond::example_excess()
            )
        )
    );
}
