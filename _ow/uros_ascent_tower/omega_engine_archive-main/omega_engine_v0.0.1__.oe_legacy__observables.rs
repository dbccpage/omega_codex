
use super::density_matrix::DensityMatrix;

pub trait Observable {
    fn measure(&self, rho: &DensityMatrix) -> f64;
}

pub struct VonNeumannEntropy;

impl Observable for VonNeumannEntropy {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.von_neumann_entropy()
    }
}

pub struct Purity;

impl Observable for Purity {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.purity()
    }
}

pub struct L1Coherence;

impl Observable for L1Coherence {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.l1_coherence()
    }
}

pub struct SBEObservables {
    pub entropy_nats: f64,
    pub entropy_bits: f64,
    pub purity: f64,
    pub coherence: f64,
}

impl SBEObservables {
    pub fn from_density_matrix(rho: &DensityMatrix) -> Self {
        let entropy_nats = rho.von_neumann_entropy();
        SBEObservables {
            entropy_nats,
            entropy_bits: entropy_nats / std::f64::consts::LN_2,
            purity: rho.purity(),
            coherence: rho.l1_coherence(),
        }
    }
}

pub fn classify_symmetry(purity: f64, coherence: f64, dim: usize) -> &'static str {
    let max_mixed_purity = 1.0 / dim as f64;
    if purity > 0.9 {
        "pure"
    } else if purity < max_mixed_purity * 2.0 {
        "maximally_mixed"
    } else if coherence > 0.5 {
        "coherent"
    } else {
        "classical"
    }
}
