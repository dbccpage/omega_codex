// use crate::obstruction_engine::types::topos::algebra::graded_element::Parity;
use nalgebra::{Complex, DMatrix, DVector};
use serde::{Deserialize, Serialize};

// ─── Real Types ───────────────────────────────────────────────────────────────

#[derive(Clone)]
pub struct DensityMatrix {
    pub rho: DMatrix<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumState {
    pub dim: usize,
    pub data: Vec<f64>,
    pub classical_shadow: String,
    // Note: Analysis properties (entropy, purity) historically cached here have been removed
    // since metric caching in state objects violates clean BaseType separation.
    // #[serde(default)]
    // pub grading: Option<Vec<Parity>>,
}

// ─── Complex Types ────────────────────────────────────────────────────────────

/// Complex amplitude vector: |ψ⟩ ∈ ℂⁿ
pub type CVector = DVector<Complex<f64>>;

/// Complex density matrix: ρ ∈ ℂⁿˣⁿ, Hermitian, Tr(ρ)=1, ρ ≥ 0
#[derive(Clone)]
pub struct ComplexDensityMatrix {
    pub rho: DMatrix<Complex<f64>>,
}

impl ComplexDensityMatrix {
    /// Enforce Hermiticity numerically: ρ ← (ρ + ρ†) / 2
    pub fn hermitian_project(&mut self) {
        let adj = self.rho.adjoint();
        self.rho = (self.rho.clone() + adj) * Complex::new(0.5, 0.0);
    }

    /// Build from pure complex state: ρ = |ψ⟩⟨ψ|
    pub fn from_pure_state(psi: &CVector) -> Self {
        let rho = psi * psi.adjoint();
        let mut dm = ComplexDensityMatrix { rho };
        dm.hermitian_project();
        dm
    }

    pub fn dim(&self) -> usize {
        self.rho.nrows()
    }

    /// Embed into a 2n×2n real block matrix for use with real eigensolvers:
    ///   A + iB  →  [[A, -B], [B, A]]
    pub fn to_real_block(&self) -> DMatrix<f64> {
        let n = self.rho.nrows();
        let mut out = DMatrix::zeros(2 * n, 2 * n);
        for i in 0..n {
            for j in 0..n {
                let c = self.rho[(i, j)];
                out[(i, j)] = c.re; // A top-left
                out[(i, j + n)] = -c.im; // -B top-right
                out[(i + n, j)] = c.im; // B bottom-left
                out[(i + n, j + n)] = c.re; // A bottom-right
            }
        }
        out
    }
}

impl std::fmt::Debug for ComplexDensityMatrix {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "ComplexDensityMatrix({}×{})",
            self.rho.nrows(),
            self.rho.ncols()
        )
    }
}
