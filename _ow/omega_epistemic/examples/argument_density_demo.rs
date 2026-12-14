//! Demonstration: argument densities, interference, phases from transport.
//! Run: cargo run --example argument_density_demo

use omega_epistemic::argument::{self, Candidate, LiftExperiment};

fn main() {
    println!("=== The density of an argument: l^1 vs l^2 ===\n");
    let exp = LiftExperiment::orthogonal_pair();
    let qd = exp.diagonal_question();
    let qc = exp.coupling_question();
    println!(
        "two orthogonal candidates, equal weights (all arithmetic dyadic-exact):"
    );
    println!(
        "  diagonal question (candidate-decomposable): mixture {:.4} vs coherent {:.4}  -> lift REDUNDANT",
        argument::expectation(&exp.mix, &qd).value(),
        argument::expectation(&exp.coh, &qd).value()
    );
    println!(
        "  coupling question (couples candidates):    mixture {:.4} vs coherent {:.4}  -> lift ADDS structure (interference)",
        argument::expectation(&exp.mix, &qc).value(),
        argument::expectation(&exp.coh, &qc).value()
    );

    // declared phase transport
    let u = exp.phase_transport();
    let coh_t = argument::transport(&exp.coh, &u, omega_epistemic::density::Check::Numerical(1e-9)).unwrap();
    println!("\ndeclared transport U = diag(1, i) (a reformulation with a phase):");
    println!(
        "  diagonal question: {:.4} (phases invisible)",
        argument::expectation(&coh_t, &qd).value()
    );
    println!(
        "  coupling question: {:.4} (relative phase changes the interference; phase DERIVED from the declared transformation, never invented)",
        argument::expectation(&coh_t, &qc).value()
    );

    // overlapping features
    let cands = vec![
        Candidate { id: "uses-lemma-L + targets-S".into(), weight: 0.5, features: vec![1.0, 1.0, 0.0] },
        Candidate { id: "uses-lemma-L + targets-T".into(), weight: 0.5, features: vec![1.0, 0.0, 1.0] },
    ];
    let mix = argument::mixture_density(&cands, omega_epistemic::density::Check::Numerical(1e-9)).unwrap();
    let coh = argument::coherent_density(&cands, omega_epistemic::density::Check::Numerical(1e-9)).unwrap();
    let gap = omega_epistemic::density::trace_distance(&mix, &coh);
    println!(
        "\noverlapping candidates (share the lemma feature): lift gap (trace distance mixture vs coherent) = {:.4} — off-diagonal terms justified by shared structure",
        gap.value()
    );
    let g = argument::overlap_matrix(&cands);
    println!("overlap matrix (justified off-diagonals): [[{:.3}, {:.3}], [{:.3}, {:.3}]]",
        g.get_re(0, 0), g.get_re(0, 1), g.get_re(1, 0), g.get_re(1, 1));
}
