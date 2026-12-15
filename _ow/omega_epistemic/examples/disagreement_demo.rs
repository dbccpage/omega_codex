//! Demonstration: quantum disagreement — exact obstruction solvers and the
//! KCBS contextuality witness.
//! Run: cargo run --example disagreement_demo

use omega_epistemic::authority::ExactVerdict;
use omega_epistemic::obstruction::{self, Sat};

fn main() {
    println!("=== Quantum disagreement: local green, global red ===\n");
    println!("Three commitments: x1^x2 = 1, x2^x3 = 1, x3^x1 = 1\n");

    let tri = Sat::triangle();
    for drop in 0..3 {
        let mut reduced = tri.clone();
        reduced.drop_constraint_pair(drop);
        match reduced.solve() {
            ExactVerdict::SatSatisfied { assignment } => {
                println!("drop constraint {}: satisfiable, e.g. {:?}", drop, bits(&assignment));
            }
            v => println!("drop constraint {}: {:?}", drop, v),
        }
    }
    match tri.solve() {
        ExactVerdict::SatUnsat { core } => {
            println!("all three together: UNSATISFIABLE; verified core (clause indices) {:?}", core);
        }
        v => println!("unexpected: {:?}", v),
    }
    let eqs = obstruction::triangle_f2();
    match obstruction::solve_f2(&eqs) {
        obstruction::F2Verdict::Inconsistent { certificate } => {
            println!(
                "F2 cohomological certificate: equations {:?} XOR to variables=0, rhs=1 (verified: {})",
                certificate,
                obstruction::verify_f2_certificate(&eqs, &certificate)
            );
        }
        _ => unreachable!(),
    }
    let sheaf = obstruction::SheafProblem::triangle_sheaf();
    match sheaf.global_section() {
        ExactVerdict::NoGlobalSection { witness_contexts } => {
            println!(
                "sheaf gluing: no global section over contexts {:?} (every pair of contexts admits local sections)",
                witness_contexts
            );
        }
        v => println!("unexpected: {:?}", v),
    }

    println!("\n=== KCBS pentagon: locally reasonable judgments, jointly impossible ===\n");
    println!("five yes/no judgments; adjacent judgments are mutually exclusive;");
    let (classical, cases) = obstruction::kcbs_classical_bound();
    println!(
        "classical joint assignments (exhaustive over {} cases): at most {} 'yes' answers",
        cases, classical
    );
    let quantum = obstruction::kcbs_quantum_value();
    println!(
        "coherent epistemic state |z>: sum of yes-probabilities = {:.6} (sqrt(5) = {:.6})",
        quantum,
        5.0f64.sqrt()
    );
    println!(
        "adjacent orthogonality verified: {}",
        obstruction::kcbs_adjacent_orthogonal(1e-12)
    );
    println!(
        "violation: {:.6} > {} — the disagreement is witnessed, not averaged away",
        quantum,
        classical
    );
    println!("\nReading: each judgment is individually admissible and pairwise consistent (local green);");
    println!("no classical global assignment explains the statistics (global red); a coherent state");
    println!("carries the incompatibility as structure rather than noise.");
}

fn bits(a: &[bool]) -> Vec<u8> {
    a.iter().map(|&b| if b { 1 } else { 0 }).collect()
}
