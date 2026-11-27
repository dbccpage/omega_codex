//! Replaces `scripts/check_obstruction_readings_census.py`: prints the result as one JSON
//! line (sorted keys), the label and bound, then PASS or FAIL. Exit status 0 exactly on PASS.

use checks_g04::obstruction_readings as oc;
use checks_g04::pyjson::{dumps, SORTED};

fn main() {
    let result = oc::run_checks(&oc::expected());
    println!("{}", dumps(&result.to_json(), SORTED));
    println!("{} bound: {}", oc::LABEL, oc::BOUND);
    println!("{}", if result.ok { "PASS" } else { "FAIL" });
    std::process::exit(if result.ok { 0 } else { 1 });
}
