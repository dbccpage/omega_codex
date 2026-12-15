
use super::complex::C64;
use super::eigensolver::{jacobi_eigen_full, jacobi_eigenvalues};

#[derive(Clone, Debug)]
pub struct DensityMatrix {
    pub dim: usize,
    pub data: Vec<C64>,
}

impl DensityMatrix {

    pub fn pure(psi: &[C64]) -> Self {
        let dim = psi.len();
        assert!(dim > 0, "state vector must be non-empty");
        let norm2: f64 = psi.iter().map(|c| c.norm_sq()).sum();
        assert!(
            norm2.is_finite() && norm2 > 1e-30,
            "state vector must be non-zero and finite"
        );
        let inv = 1.0 / norm2; // single division, not two sqrt+scale

        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| (psi[i] * psi[j].conj()) * inv)
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn maximally_mixed(dim: usize) -> Self {
        assert!(dim > 0);
        let p = 1.0 / dim as f64;
        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| if i == j { C64::real(p) } else { C64::ZERO }))
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn from_probabilities(probs: &[f64]) -> Self {
        let dim = probs.len();
        assert!(dim > 0);
        let sum: f64 = probs.iter().sum();
        assert!(
            sum.is_finite() && sum > 1e-30,
            "probabilities must sum to > 0 and be finite"
        );

        let data = (0..dim)
            .flat_map(|i| {
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(probs[i] / sum)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn from_bloch(r: [f64; 3]) -> Self {
        let norm2 = r[0] * r[0] + r[1] * r[1] + r[2] * r[2];
        assert!(
            norm2 <= 1.0 + 1e-10,
            "|r| must be ≤ 1, got {:.6}",
            norm2.sqrt()
        );

        let data = vec![
            C64::real((1.0 + r[2]) / 2.0),
            C64::new(r[0] / 2.0, -r[1] / 2.0),
            C64::new(r[0] / 2.0, r[1] / 2.0),
            C64::real((1.0 - r[2]) / 2.0),
        ];
        DensityMatrix { dim: 2, data }
    }

    pub fn thermal(energies: &[f64], beta: f64) -> Self {
        let dim = energies.len();
        assert!(dim > 0);
        let e_min = energies.iter().cloned().fold(f64::INFINITY, f64::min);
        let boltzmann: Vec<f64> = energies
            .iter()
            .map(|e| (-beta * (e - e_min)).exp())
            .collect();
        let z: f64 = boltzmann.iter().sum();

        let data = (0..dim)
            .flat_map(|i| {
                let b_i = boltzmann[i];
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(b_i / z)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn from_hermitian(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, false)
    }

    pub fn from_hermitian_psd(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, true)
    }

    fn from_hermitian_impl(dim: usize, mut data: Vec<C64>, enforce_psd: bool) -> Self {
        assert_eq!(data.len(), dim * dim);
        (0..dim).for_each(|i| {
            ((i + 1)..dim).for_each(|j| {
                let avg = (data[i * dim + j] + data[j * dim + i].conj()).scale(0.5);
                data[i * dim + j] = avg;
                data[j * dim + i] = avg.conj();
            });
            data[i * dim + i].im = 0.0;
        });
        let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
        assert!(
            tr.is_finite() && tr > 1e-30,
            "trace must be positive and finite"
        );
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

        if enforce_psd {
            let mut dm = DensityMatrix { dim, data };
            let (eigs, vecs) = dm.eigendecomposition();
            let mut reconstructed = vec![C64::ZERO; dim * dim];
            (0..dim)
                .filter(|&col| eigs[col].max(0.0) >= 1e-15)
                .for_each(|col| {
                    let lam = eigs[col].max(0.0);
                    (0..dim)
                        .flat_map(|i| (0..dim).map(move |j| (i, j)))
                        .for_each(|(i, j)| {
                            reconstructed[i * dim + j] +=
                                (vecs[i * dim + col] * vecs[j * dim + col].conj()).scale(lam);
                        });
                });
            let new_tr: f64 = (0..dim).map(|i| reconstructed[i * dim + i].re).sum();
            if new_tr > 1e-30 {
                reconstructed
                    .iter_mut()
                    .for_each(|x| *x = x.scale(1.0 / new_tr));
            }
            dm.data = reconstructed;
            dm
        } else {
            DensityMatrix { dim, data }
        }
    }

    pub fn get(&self, i: usize, j: usize) -> C64 {
        debug_assert!(
            i < self.dim && j < self.dim,
            "DensityMatrix::get OOB: ({},{}) for dim {}",
            i,
            j,
            self.dim
        );
        self.data[i * self.dim + j]
    }

    pub fn trace(&self) -> f64 {
        (0..self.dim).map(|i| self.data[i * self.dim + i].re).sum()
    }

    pub fn purity(&self) -> f64 {
        self.data.iter().map(|c| c.norm_sq()).sum()
    }

    pub fn von_neumann_entropy(&self) -> f64 {
        let eigenvalues = self.eigenvalues();
        eigenvalues
            .iter()
            .map(|&lam| lam.max(0.0))
            .filter(|&lam| lam > 1e-15)
            .map(|lam| -lam * lam.ln())
            .sum()
    }

    pub fn entropy_bits(&self) -> f64 {
        self.von_neumann_entropy() / std::f64::consts::LN_2
    }

    pub fn l1_coherence(&self) -> f64 {
        let total: f64 = self.data.iter().map(|c| c.norm()).sum();
        let diag: f64 = (0..self.dim)
            .map(|i| self.data[i * self.dim + i].norm())
            .sum();
        (total - diag).max(0.0)
    }

    pub fn expectation(&self, observable: &DensityMatrix) -> C64 {
        assert_eq!(self.dim, observable.dim);
        let n = self.dim;
        (0..n)
            .flat_map(|i| (0..n).map(move |k| (i, k)))
            .map(|(i, k)| self.data[i * n + k] * observable.data[k * n + i])
            .fold(C64::ZERO, |acc, x| acc + x)
    }

    pub fn bloch_vector(&self) -> Option<[f64; 3]> {
        if self.dim != 2 {
            return None;
        }
        Some([
            2.0 * self.data[2].re,             // rₓ = 2·Re(ρ₁₀)
            2.0 * self.data[2].im,             // rᵧ = 2·Im(ρ₁₀)
            self.data[0].re - self.data[3].re, // r_z = ρ₀₀ - ρ₁₁
        ])
    }

    pub fn eigenvalues(&self) -> Vec<f64> {
        let mut work = self.data.clone();
        jacobi_eigenvalues(&mut work, self.dim)
    }

    pub fn eigendecomposition(&self) -> (Vec<f64>, Vec<C64>) {
        let mut work = self.data.clone();
        jacobi_eigen_full(&mut work, self.dim)
    }

    pub fn largest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::largest_eigenvalue(&real_mat)
    }

    pub fn smallest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::smallest_eigenvalue(&real_mat)
    }

    pub fn entropy_fast(&self, k: usize) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::entropy_approx(&real_mat, k)
    }

    pub fn is_valid(&self) -> bool {
        if (self.trace() - 1.0).abs() > 1e-10 {
            return false;
        }
        let hermitian_ok = (0..self.dim)
            .flat_map(|i| ((i + 1)..self.dim).map(move |j| (i, j)))
            .all(|(i, j)| {
                let diff = self.data[i * self.dim + j] - self.data[j * self.dim + i].conj();
                diff.norm() <= 1e-10
            });
        hermitian_ok && self.eigenvalues().iter().all(|&e| e > -1e-10)
    }

    pub fn tensor_product(&self, other: &DensityMatrix) -> DensityMatrix {
        let da = self.dim;
        let db = other.dim;
        let dim = da * db;
        let data = (0..da)
            .flat_map(|ia| (0..da).map(move |ja| (ia, ja)))
            .flat_map(|(ia, ja)| {
                (0..db).flat_map(move |ib| (0..db).map(move |jb| (ia, ja, ib, jb)))
            })
            .fold(vec![C64::ZERO; dim * dim], |mut acc, (ia, ja, ib, jb)| {
                acc[(ia * db + ib) * dim + (ja * db + jb)] =
                    self.data[ia * da + ja] * other.data[ib * db + jb];
                acc
            });
        DensityMatrix { dim, data }
    }

    pub fn partial_trace_b(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_a)
            .flat_map(|ia| (0..dim_a).map(move |ja| (ia, ja)))
            .map(|(ia, ja)| {
                (0..dim_b)
                    .map(|k| self.data[(ia * dim_b + k) * self.dim + (ja * dim_b + k)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_a, data }
    }

    pub fn partial_trace_a(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_b)
            .flat_map(|ib| (0..dim_b).map(move |jb| (ib, jb)))
            .map(|(ib, jb)| {
                (0..dim_a)
                    .map(|k| self.data[(k * dim_b + ib) * self.dim + (k * dim_b + jb)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_b, data }
    }

    pub fn entanglement_entropy(&self, dim_a: usize, dim_b: usize) -> f64 {
        self.partial_trace_b(dim_a, dim_b).von_neumann_entropy()
    }

    pub fn evolve(&self, u: &[C64]) -> DensityMatrix {
        let n = self.dim;
        assert_eq!(u.len(), n * n);

        let tmp: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| u[i * n + k] * self.data[k * n + j])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        let data: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| tmp[i * n + k] * u[j * n + k].conj())
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: n, data }
    }

    pub fn measurement_probability(&self, state: &[C64]) -> f64 {
        assert_eq!(state.len(), self.dim);
        let norm2: f64 = state.iter().map(|c| c.norm_sq()).sum();
        let inv_norm = if norm2 > 1e-30 { 1.0 / norm2 } else { 1.0 };

        let sum = (0..self.dim)
            .flat_map(|i| (0..self.dim).map(move |j| (i, j)))
            .map(|(i, j)| state[i].conj() * self.data[i * self.dim + j] * state[j])
            .fold(C64::ZERO, |acc, x| acc + x);
        (sum.re * inv_norm).clamp(0.0, 1.0)
    }

    pub fn apply_kraus(&self, kraus_ops: &[Vec<C64>]) -> DensityMatrix {
        let n = self.dim;
        let result = kraus_ops
            .iter()
            .fold(vec![C64::ZERO; n * n], |mut acc, k_op| {
                assert_eq!(k_op.len(), n * n, "Kraus operator dimension mismatch");

                let tmp: Vec<C64> = (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .map(|(i, j)| {
                        (0..n)
                            .map(|p| k_op[i * n + p] * self.data[p * n + j])
                            .fold(C64::ZERO, |s, x| s + x)
                    })
                    .collect();

                (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        let s = (0..n)
                            .map(|p| tmp[i * n + p] * k_op[j * n + p].conj())
                            .fold(C64::ZERO, |s, x| s + x);
                        acc[i * n + j] += s;
                    });
                acc
            });

        DensityMatrix {
            dim: n,
            data: result,
        }
    }

    pub fn from_graph_laplacian(laplacian: &[f64], dim: usize, beta: f64) -> Self {
        assert_eq!(laplacian.len(), dim * dim);

        let lap_mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| laplacian[i * dim + j]);

        let eig = nalgebra::SymmetricEigen::new(lap_mat);
        let n = eig.eigenvalues.len();

        let e_min = eig
            .eigenvalues
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min);

        let exp_diag: Vec<f64> = (0..n)
            .map(|i| (-beta * (eig.eigenvalues[i] - e_min)).exp())
            .collect();
        let trace: f64 = exp_diag.iter().sum();

        assert!(trace.is_finite() && trace > 1e-30);
        let data: Vec<C64> = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| {
                let sum: f64 = (0..n)
                    .map(|k| {
                        (exp_diag[k] / trace) * eig.eigenvectors[(i, k)] * eig.eigenvectors[(j, k)]
                    })
                    .sum();
                C64::real(sum)
            })
            .collect();

        DensityMatrix { dim, data }
    }

    fn to_nalgebra_real(&self) -> nalgebra::DMatrix<f64> {
        let n = self.dim;
        nalgebra::DMatrix::from_fn(n, n, |i, j| self.data[i * n + j].re)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;

    #[test]
    fn test_purity_pure_state() {
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::ONE;
        assert!((dm.purity() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_partial_trace() {
        let dm_a = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let dm_b = DensityMatrix::maximally_mixed(2);
        let combined = DensityMatrix::tensor_product(&dm_a, &dm_b);
        let recovered_a = combined.partial_trace_b(2, 2);
        assert!((recovered_a.purity() - 1.0).abs() < 1e-10);
        assert!((recovered_a.get(0, 0).re - 1.0).abs() < 1e-10);
    }
}
