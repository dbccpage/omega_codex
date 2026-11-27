//! Fourteenth discharge check. Calls the two-relation census through the new module.

use checks_g10::h3_discharge_fourteenth;

#[test]
fn discharge_fourteenth_census() {
    h3_discharge_fourteenth::discharge_fourteenth();
}
