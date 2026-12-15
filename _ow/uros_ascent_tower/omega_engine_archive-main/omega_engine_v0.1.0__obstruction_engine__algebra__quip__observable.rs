use super::monoidal::{CMatrix, C64};
use super::project::{complex_to_real_block, HermitianPart};

pub trait Observable<A> {
    fn measure(&self, a: &A) -> f64;
}

pub struct Purity;
pub struct Entropy;

fn trace_complex(m: &CMatrix) -> C64 {
    let mut tr = C64::new(0.0, 0.0);
    for i in 0..m.nrows() {
        tr += m[(i, i)];
    }
    tr
}

impl Observable<CMatrix> for Purity {
    fn measure(&self, rho: &CMatrix) -> f64 {
        let p = trace_complex(&(rho * rho)).re;
        if p.is_finite() {
            p.clamp(0.0, 1.0)
        } else {
            1.0
        }
    }
}

impl Observable<CMatrix> for Entropy {
    fn measure(&self, rho: &CMatrix) -> f64 {
        let herm = rho.hermitian_part();
        let block = complex_to_real_block(&herm);
        let sym = (&block + block.transpose()) * 0.5;
        let eig = nalgebra::SymmetricEigen::new(sym);

        eig.eigenvalues
            .iter()
            .copied()
            .filter(|&lam| lam > 1e-15)
            .step_by(2) // 2nx2n real block eigenvalues come in pairs, step by 2
            .map(|lam| -lam * lam.ln())
            .sum::<f64>()
            .max(0.0)
    }
}
