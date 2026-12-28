use nalgebra::{Complex, DMatrix};
use serde::{Deserialize, Serialize};
use std::f64::consts::PI;

/// --- yaml
/// title: victoria_conundrum
/// file_name: victoria_conundrum.rs
/// status: Diamond
/// invariance_level: Tier 1
/// logic_system: Complex Probability Amplitudes (ℂ)
/// substrate: Rust
/// ---

/// VictoriaEngine computes subradiant matrices identifying topology.
pub struct VictoriaEngine {
    pub num_atoms: usize,
    pub spacing: f64, // d / lambda
}

impl VictoriaEngine {
    pub fn new(num_atoms: usize, spacing: f64) -> Self {
        Self { num_atoms, spacing }
    }

    /// Calculate cooperative decay matrix Gamma_ij = sin(kr_ij) / (kr_ij)
    pub fn build_cooperative_decay_matrix(&self) -> DMatrix<f64> {
        let k = 2.0 * PI;
        let d = self.spacing;
        let mut gamma = DMatrix::zeros(self.num_atoms, self.num_atoms);

        for i in 0..self.num_atoms {
            for j in 0..self.num_atoms {
                if i == j {
                    gamma[(i, j)] = 1.0;
                } else {
                    let rx = k * d * ((i as f64) - (j as f64)).abs();
                    gamma[(i, j)] = rx.sin() / rx;
                }
            }
        }
        gamma
    }

    /// Finds Cohomological Holes (subradiant states below threshold)
    pub fn find_cohomological_holes(
        &self,
        gamma: &DMatrix<f64>,
        subradiance_threshold: f64,
    ) -> usize {
        let eig = gamma.symmetric_eigen();
        let evals = eig.eigenvalues;
        let evecs = eig.eigenvectors;

        let mut holes = 0;
        for j in 0..self.num_atoms {
            if evals[j] < subradiance_threshold {
                let vec = evecs.column(j);
                let mut phase_flips = 0;

                for i in 0..(self.num_atoms - 1) {
                    if vec[i].signum() != vec[i + 1].signum() {
                        phase_flips += 1;
                    }
                }

                // Subradiant states with heavy structural phase-flips represent non-trivial mappings
                // (High momentum / anti-correlated spins trapping the photon).
                if phase_flips as f64 >= (self.num_atoms as f64) / 4.0 {
                    holes += 1;
                }
            }
        }
        holes
    }
}
