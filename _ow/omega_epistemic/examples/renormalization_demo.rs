//! Demonstration: renormalization over epistemic presentations.
//! Run: cargo run --example renormalization_demo

use omega_epistemic::channel::{Admission, Channel};
use omega_epistemic::coarse;
use omega_epistemic::linalg::Mat;

fn xor_diag(a: usize, b: usize) -> Vec<f64> {
    (0..8usize)
        .map(|x| {
            let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
            ((bits[a] ^ bits[b])) as f64
        })
        .collect()
}

fn name_bits(x: usize) -> String {
    let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
    format!("({},{},{})", bits[0], bits[1], bits[2])
}

fn main() {
    println!("=== Renormalization: protected-query preservation under coarse-graining ===\n");
    println!("State space: 3 epistemic variables (x1,x2,x3); coarse-graining = forget x2 (partial trace).\n");
    let ch = Channel::partial_trace_channel(&[2, 2, 2], &[0, 2]).unwrap();
    println!("channel admission: {} (bitwise TP)\n", ch.admission);

    for (name, a, b) in [("XOR(x1,x2)", 0usize, 1usize), ("XOR(x2,x3)", 1usize, 2usize), ("XOR(x1,x3)", 0usize, 2usize)] {
        let q = xor_diag(a, b);
        match coarse::solve_preservation_diagonal(&ch, &q) {
            coarse::Preservation::Solved { q_hat } => {
                let defect = coarse::observable_defect(&ch, &Mat::diag(&q_hat), &Mat::diag(&q));
                let zero = defect.data.iter().all(|v| v.re == 0.0 && v.im == 0.0);
                println!(
                    "{}: PRESERVED exactly (defect bitwise zero: {}); coarse observable {:?}",
                    name, zero, q_hat
                );
            }
            coarse::Preservation::Impossible { witness } => {
                println!(
                    "{}: IMPOSSIBLE to preserve — relevance witness states {} vs {} (identical coarse image, different protected value). The x2 distinction must be restored.",
                    name, name_bits(witness.0), name_bits(witness.1)
                );
            }
        }
    }

    println!("\n--- uniform residual (worst case over ALL states) ---");
    // propose a wrong coarse observable for XOR12: constant 1/2
    let defect = coarse::observable_defect(&ch, &Mat::diag(&[0.5; 4]), &Mat::diag(&xor_diag(0, 1)));
    println!("proposed coarse observable q_hat = 1/2: uniform residual = {:.4}", coarse::uniform_residual(&defect));

    println!("\n--- fixed points of repeated abstraction ---");
    let p0 = Mat::diag(&[1.0, 0.0]);
    let p1 = Mat::diag(&[0.0, 1.0]);
    let deph = Channel::dephasing_basis(&[p0, p1], Admission::ExactTracePreserving).unwrap();
    let rho = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);
    let (fixed, dists) = coarse::iterate_fixed_point(&deph, &rho, 4);
    println!(
        "dephasing flow from |+><+|: step distances {:?} -> fixed point diag(1/2,1/2); idempotent from step 2 (exact)",
        dists
    );
    println!(
        "two different microscopic states with the same diagonal reach the same fixed point: 'different microscopic arguments, same effective reasoning structure'"
    );
    let rho2 = Mat::diag(&[0.25, 0.75]);
    let (fixed2, dists2) = coarse::iterate_fixed_point(&deph, &rho2, 2);
    let d = omega_epistemic::density::trace_distance(
        &omega_epistemic::density::Density::try_from_mat(fixed.clone(), omega_epistemic::density::Check::ExactDyadic).unwrap(),
        &omega_epistemic::density::Density::try_from_mat(fixed2.clone(), omega_epistemic::density::Check::ExactDyadic).unwrap(),
    );
    println!("flow from diag(1/4,3/4): step distances {:?}; fixed points differ by trace distance {:.3} (the diagonal is the relevant structure)", dists2, d.value());
}
