pub mod diffgeo;
pub mod geodesic_triangle;

// Quantum geometry re-exports (inlined from former l022_1 facade).
pub use crate::ascent::lambdas::l097::sbe::metrics::{
    bures_distance, quantum_fidelity, relative_entropy, trace_distance, BuresDistance,
    QuantumMetric, RelativeEntropy, TraceDistance,
};

pub use crate::ascent::lambdas::l097::sbe::trajectory::{
    bures_angle, qfi_statistical_speed, quantum_fisher_information,
};
