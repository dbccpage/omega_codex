use super::monoidal::{CMatrix, C64};
use nalgebra::SymmetricEigen;

pub trait ProjectNormalized: Sized {
    fn project_normalized(&self) -> Self;
}

pub trait HermitianPart: Sized {
    fn hermitian_part(&self) -> Self;
}

impl HermitianPart for CMatrix {
    fn hermitian_part(&self) -> Self {
        (self + self.adjoint()) * C64::new(0.5, 0.0)
    }
}

pub fn complex_to_real_block(rho: &CMatrix) -> nalgebra::DMatrix<f64> {
    let n = rho.nrows();
    let mut block = nalgebra::DMatrix::zeros(2 * n, 2 * n);
    for i in 0..n {
        for j in 0..n {
            let value = rho[(i, j)];
            block[(i, j)] = value.re;
            block[(i, j + n)] = -value.im;
            block[(i + n, j)] = value.im;
            block[(i + n, j + n)] = value.re;
        }
    }
    block
}

pub fn real_block_to_complex(block: &nalgebra::DMatrix<f64>) -> CMatrix {
    let n = block.nrows() / 2;
    let mut rho = CMatrix::zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            // Apply J-invariance averaging to preserve complex structure despite numerical degeneracy
            let a = 0.5 * (block[(i, j)] + block[(i + n, j + n)]);
            let b = 0.5 * (block[(i + n, j)] - block[(i, j + n)]);
            rho[(i, j)] = C64::new(a, b);
        }
    }
    rho
}

impl ProjectNormalized for CMatrix {
    fn project_normalized(&self) -> Self {
        let herm = self.hermitian_part();
        let n = herm.nrows();
        let block = complex_to_real_block(&herm);
        let eig = SymmetricEigen::new(block);

        let mut rebuilt_block = nalgebra::DMatrix::zeros(2 * n, 2 * n);
        for k in 0..eig.eigenvalues.len() {
            let lambda = eig.eigenvalues[k].max(0.0);
            if lambda <= 0.0 {
                continue;
            }
            let v = eig.eigenvectors.column(k).clone_owned();
            rebuilt_block += lambda * &v * v.transpose();
        }

        let mut rebuilt = real_block_to_complex(&rebuilt_block).hermitian_part();

        let mut trace = 0.0;
        for i in 0..n {
            trace += rebuilt[(i, i)].re;
        }

        if trace > 1e-15 {
            rebuilt /= C64::new(trace, 0.0);
            rebuilt
        } else {
            let mut id = CMatrix::zeros(n, n);
            for i in 0..n {
                id[(i, i)] = C64::new(1.0 / n as f64, 0.0);
            }
            id
        }
    }
}
