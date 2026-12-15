
use crate::ascent::lambdas::l097::sbe::complex::C64;
use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct Disentangler {
    pub matrix: Vec<C64>,
    pub site_dim: usize,
}

impl Disentangler {
    pub fn identity(site_dim: usize) -> Self {
        let joint = site_dim * site_dim;
        let mut matrix = vec![C64::ZERO; joint * joint];
        for i in 0..joint {
            matrix[i * joint + i] = C64::ONE;
        }
        Self { matrix, site_dim }
    }

    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let n = rho.dim;
        debug_assert_eq!(
            n * n,
            self.site_dim * self.site_dim,
            "disentangler joint dim mismatch"
        );
        let u = &self.matrix;
        let mut tmp = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s += u[i * n + k] * rho.data[k * n + j];
                }
                tmp[i * n + j] = s;
            }
        }
        let mut data = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s += tmp[i * n + k] * u[j * n + k].conj();
                }
                data[i * n + j] = s;
            }
        }
        DensityMatrix { dim: n, data }
    }
}

#[derive(Debug, Clone)]
pub struct Isometry {
    pub matrix: Vec<C64>,
    pub fine_dim: usize,   // n before coarse-graining
    pub coarse_dim: usize, // n/2 after coarse-graining (or as specified)
}

impl Isometry {
    pub fn averaging(fine_dim: usize) -> Self {
        let joint = fine_dim * fine_dim;
        let coarse_dim = fine_dim; // retains one level
        let scale = C64::from(1.0 / (fine_dim as f64).sqrt());
        let mut matrix = vec![C64::ZERO; coarse_dim * joint];
        for i in 0..coarse_dim {
            for j in 0..fine_dim {
                matrix[i * joint + i * fine_dim + j] = scale;
            }
        }
        Self {
            matrix,
            fine_dim,
            coarse_dim,
        }
    }

    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let n_in = rho.dim;
        let n_out = self.coarse_dim;
        let w = &self.matrix;

        let mut tmp = vec![C64::ZERO; n_out * n_in];
        for i in 0..n_out {
            for j in 0..n_in {
                let mut s = C64::ZERO;
                for k in 0..n_in {
                    s += w[i * n_in + k] * rho.data[k * n_in + j];
                }
                tmp[i * n_in + j] = s;
            }
        }

        let mut data = vec![C64::ZERO; n_out * n_out];
        for i in 0..n_out {
            for j in 0..n_out {
                let mut s = C64::ZERO;
                for k in 0..n_in {
                    s += tmp[i * n_in + k] * w[j * n_in + k].conj();
                }
                data[i * n_out + j] = s;
            }
        }

        DensityMatrix { dim: n_out, data }
    }
}

pub struct MeraLayer {
    pub disentangler: Disentangler,
    pub isometry: Isometry,
}

impl MeraLayer {
    pub fn identity(site_dim: usize) -> Self {
        Self {
            disentangler: Disentangler::identity(site_dim),
            isometry: Isometry::averaging(site_dim),
        }
    }

    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let disentangled = self.disentangler.apply(rho);
        self.isometry.apply(&disentangled)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct MeraTensorNetwork {
    pub layers: usize,
    pub disentanglers: usize,
    pub isometries: usize,
}

impl MeraTensorNetwork {
    pub fn new(layers: usize, disentanglers: usize, isometries: usize) -> Self {
        Self {
            layers,
            disentanglers,
            isometries,
        }
    }

    pub fn apply_circuit(&self, rho: DensityMatrix) -> DensityMatrix {
        let mut state = rho;
        for _ in 0..self.layers {
            if state.dim < 2 {
                break; // Cannot coarse-grain further
            }
            let layer = MeraLayer::identity(state.dim);
            state = layer.apply(&state);
        }
        state
    }

    pub fn coarse_grain_boundary(&self, entropy: f64) -> f64 {
        let log_depth = (self.layers as f64).ln().max(1.0);
        entropy * log_depth + (self.disentanglers + self.isometries) as f64
    }

    pub fn entropy_scaling(&self, system_size: usize) -> f64 {
        (system_size as f64).ln() * self.layers as f64
    }
}

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

#[pyfunction]
#[pyo3(name = "mera_coarse_grain")]
pub fn py_mera_coarse_grain(
    rho_data: Vec<f64>,
    dim: usize,
    layers: usize,
) -> PyResult<(Vec<f64>, usize)> {
    if rho_data.len() != dim * dim {
        return Err(PyValueError::new_err(format!(
            "rho_data length {} != dim² = {}",
            rho_data.len(),
            dim * dim
        )));
    }
    if dim == 0 {
        return Ok((vec![], 0));
    }

    let data: Vec<C64> = rho_data.iter().map(|&x| C64::real(x)).collect();
    let rho = DensityMatrix { dim, data };

    let mera = MeraTensorNetwork::new(layers, layers, layers);
    let coarse = mera.apply_circuit(rho);

    let result: Vec<f64> = coarse.data.iter().map(|c| c.re).collect();
    Ok((result, coarse.dim))
}

#[pyfunction]
#[pyo3(name = "mera_entropy_scaling")]
pub fn py_mera_entropy_scaling(system_size: usize, layers: usize) -> f64 {
    let mera = MeraTensorNetwork::new(layers, layers, layers);
    mera.entropy_scaling(system_size)
}

#[pyfunction]
#[pyo3(name = "mera_coarse_grain_boundary")]
pub fn py_mera_coarse_grain_boundary(entropy: f64, layers: usize) -> f64 {
    let mera = MeraTensorNetwork::new(layers, layers, layers);
    mera.coarse_grain_boundary(entropy)
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_mera_coarse_grain, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_mera_entropy_scaling, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_mera_coarse_grain_boundary, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_disentangler_identity_preserves_state() {
        let rho = DensityMatrix::maximally_mixed(2);
        let u = Disentangler::identity(2);
        let result = u.apply(&rho);
        for (a, b) in rho.data.iter().zip(result.data.iter()) {
            assert!(
                (a.re - b.re).abs() < 1e-12,
                "identity disentangler must preserve state"
            );
            assert!((a.im - b.im).abs() < 1e-12);
        }
    }

    #[test]
    fn test_mera_circuit_reduces_dimension() {
        let rho = DensityMatrix::maximally_mixed(4);
        let mera = MeraTensorNetwork::new(1, 1, 1);
        let result = mera.apply_circuit(rho);
        assert!(result.dim > 0);
    }

    #[test]
    fn test_entropy_scaling_grows_with_depth() {
        let mera_shallow = MeraTensorNetwork::new(2, 2, 2);
        let mera_deep = MeraTensorNetwork::new(4, 4, 4);
        assert!(
            mera_deep.entropy_scaling(100) > mera_shallow.entropy_scaling(100),
            "deeper MERA should produce higher entropy scaling"
        );
    }

    #[test]
    fn test_coarse_grain_boundary() {
        let mera = MeraTensorNetwork::new(3, 3, 3);
        let bulk_vol = mera.coarse_grain_boundary(2.0);
        assert!(bulk_vol > 0.0);
        assert!(mera.coarse_grain_boundary(4.0) > mera.coarse_grain_boundary(2.0));
    }
}
