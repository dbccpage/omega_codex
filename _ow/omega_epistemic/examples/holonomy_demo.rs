//! Demonstration: epistemic holonomy classes.
//! Run: cargo run --example holonomy_demo

use omega_epistemic::bundle;
use omega_epistemic::linalg::Mat;

fn main() {
    println!("=== Epistemic holonomy: classification of reformulation loops ===\n");
    let e1 = Mat::diag(&[1.0, 0.0]);
    let plus = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);

    let rot = bundle::rotation_loop_bundle();
    let rep = bundle::run_loop(&rot, &[0, 1, 2, 0], &e1);
    println!("1. transport rotation loop (3 x 90 deg, dyadic, exact):");
    println!("   class: {:?}", rep.class);
    println!("   {}", rep.note);
    println!("   residual: {:.3}  attribution: {}\n", rep.residual.value(), rep.attribution);

    let gp = bundle::global_phase_loop_bundle();
    let rep = bundle::run_loop(&gp, &[0, 0], &plus);
    println!("2. global phase loop (U = iI):");
    println!("   class: {:?}", rep.class);
    println!("   {} — a pure global phase is NOT reported as curvature\n", rep.note);

    let fg = bundle::forgetting_loop_bundle();
    let rep = bundle::run_loop(&fg, &[0, 1, 0], &plus);
    println!("3. forgetting loop (dephase, return):");
    println!("   class: {:?}", rep.class);
    println!("   {}", rep.note);
    println!("   residual: {:.3}\n", rep.residual.value());

    let tw = bundle::identification_twist_bundle();
    let rep = bundle::run_loop(&tw, &[0, 1, 0], &e1);
    println!("4. identification twist (return map is X, not the inverse):");
    println!("   class: {:?}", rep.class);
    println!("   residual: {:.3}  attribution: {}", rep.residual.value(), rep.attribution);
    println!("   the residual is attributable to the declared fibre identification, not to transport curvature.");
}
