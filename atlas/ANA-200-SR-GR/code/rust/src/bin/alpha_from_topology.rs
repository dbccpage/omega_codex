//! Prints exact rational bounds for the three quarantined expressions of the
//! archived `42_alpha_from_topology.py`. AuthorityEffect: None. No physical claim.

use omega_general_relativity::alpha_from_topology::report;

fn main() {
    println!("quarantined: archive 3c19f4d9 (42_alpha_from_topology.py), retired Nov 2026");
    println!("{:<20} {:>26} {:>26}", "quantity", "lower bound", "upper bound");
    for (name, lo, hi) in report(40, 20) {
        println!("{:<20} {:>26} {:>26}", name, lo, hi);
    }
}
