//! Discretization defect carriers: Result(a) = value + E(a) with |E(a)| <= C a^p, checked
//! on the trapezoid rule for N = 1..64 (see `checks_g03::ftc_defect` for what is computed,
//! the negative cases and what a pass does not show). FINITE_COMPUTATION.
//!
//! Prints the counts as one JSON line, then PASS or FAIL; exit status 0 exactly on PASS.

use checks_g03::ftc_defect::run_checks;
use std::process::ExitCode;

fn main() -> ExitCode {
    let res = run_checks();
    println!("{}", res.to_json().dumps());
    println!("{}", if res.ok { "PASS" } else { "FAIL" });
    if res.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
