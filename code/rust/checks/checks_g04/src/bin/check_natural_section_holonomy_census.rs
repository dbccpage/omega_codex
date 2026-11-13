//! Replaces `scripts/check_natural_section_holonomy_census.py`: prints the result as one JSON
//! line (sorted keys), then PASS or FAIL. Exit status 0 exactly on PASS.

use checks_g04::holonomy_census as nsh;
use checks_g04::pyjson::{dumps, J, SORTED};

fn main() {
    let res = nsh::run_checks(&nsh::expected());
    let ok = res.at("ok") == &J::Bool(true);
    println!("{}", dumps(&res, SORTED));
    println!("{}", if ok { "PASS" } else { "FAIL" });
    std::process::exit(if ok { 0 } else { 1 });
}
