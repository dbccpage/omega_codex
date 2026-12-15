// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__observable.rs bytes=1204 sha256=9264cdb260f1f6dd722e926b1d2b3271469f6d31f2d99a5df7b71ad8b56eba32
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__observable.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__observable.rs bytes=290 sha256=8177856293d92e33f29ec80a9f8dbee278da5503740ca9f062d646fa74df1c09
//! Physics observables are diagnostic/structural only.
//! They MUST NOT be used for candidate acceptance.
//! Descent uses only Φ₁ and Ξ.

pub trait PhysicsObservable {
    type State;
    type Value;

    fn measure_structural(&self, state: &Self::State) -> Self::Value;
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__observable.rs
