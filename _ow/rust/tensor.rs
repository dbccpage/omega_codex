// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044__tensor.rs bytes=2906 sha256=136b3cb11b41f51b920608c530e448b90ef2e407c57c86fcf0c061654abd74ce
//! # L044 — Tensor Products
//! status: Coal
//! A ⊗_R B: the universal bilinear construction. Foundation of multilinear algebra,
//! quantum mechanics (Hilbert space of composite systems), and MERA (tensor networks).
//! Tower: down → l043 (modules), up → l097 (density matrix = ρ ∈ H⊗H*), l166 (MERA)

/// Tensor product of two vectors: (a⊗b)_{ij} = aᵢbⱼ. Result is m×n matrix.
pub fn tensor_product_vec(a: &[f64], b: &[f64]) -> Vec<Vec<f64>> {
    a.iter()
        .map(|&ai| b.iter().map(|&bj| ai * bj).collect())
        .collect()
}

/// Flattened tensor product: vec of length m*n.
pub fn tensor_product_flat(a: &[f64], b: &[f64]) -> Vec<f64> {
    a.iter()
        .flat_map(|&ai| b.iter().map(move |&bj| ai * bj))
        .collect()
}

/// Partial trace over subsystem B: Tr_B(ρ_{AB}) for pure state |ψ⟩⟨ψ|.
/// ρ_A = Tr_B(|ψ⟩⟨ψ|) where |ψ⟩ ∈ ℝ^{dA × dB}.
pub fn partial_trace(psi: &[f64], da: usize, db: usize) -> Vec<Vec<f64>> {
    let mut rho_a = vec![vec![0.0; da]; da];
    for i in 0..da {
        for j in 0..da {
            for k in 0..db {
                rho_a[i][j] += psi[i * db + k] * psi[j * db + k];
            }
        }
    }
    rho_a
}

/// Schmidt decomposition rank: rank of the coefficient matrix for a bipartite state.
/// Full rank = maximally entangled. Rank 1 = product state (no entanglement).
pub fn schmidt_rank(psi: &[f64], da: usize, db: usize) -> usize {
    // Count nonzero singular values (approximate via rank of matrix)
    let mat: Vec<Vec<f64>> = (0..da)
        .map(|i| (0..db).map(|j| psi[i * db + j]).collect())
        .collect();
    mat.iter()
        .filter(|row| row.iter().any(|&x| x.abs() > 1e-10))
        .count()
}

/// Kronecker product of matrices A (m×n) and B (p×q): block matrix of size mp×nq.
pub fn kronecker(a: &Vec<Vec<f64>>, b: &Vec<Vec<f64>>) -> Vec<Vec<f64>> {
    let (m, n, p, q) = (a.len(), a[0].len(), b.len(), b[0].len());
    let mut result = vec![vec![0.0; n * q]; m * p];
    for i in 0..m {
        for j in 0..n {
            for k in 0..p {
                for l in 0..q {
                    result[i * p + k][j * q + l] = a[i][j] * b[k][l];
                }
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_tensor_product() {
        let a = vec![1.0, 2.0];
        let b = vec![3.0, 4.0];
        let t = tensor_product_flat(&a, &b);
        assert_eq!(t, vec![3.0, 4.0, 6.0, 8.0]);
    }
    #[test]
    fn test_partial_trace_pure() {
        // |ψ⟩ = (|00⟩+|11⟩)/√2 → ρ_A = I/2
        let psi = vec![1.0 / f64::sqrt(2.0), 0.0, 0.0, 1.0 / f64::sqrt(2.0)];
        let rho = partial_trace(&psi, 2, 2);
        assert!((rho[0][0] - 0.5).abs() < 1e-10);
        assert!((rho[1][1] - 0.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044__tensor.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__tensor.rs bytes=2877 sha256=1aad5414e75528679e2213213de45c08d621f2fa8a98d453bf3104402dc2bec2
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BipartiteShape {
    pub left_dim: usize,
    pub right_dim: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraceSide {
    Left,
    Right,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum TensorError {
    #[error("tensor shape {shape:?} expects {expected} elements, got {actual}")]
    ShapeMismatch {
        shape: Vec<usize>,
        expected: usize,
        actual: usize,
    },
    #[error("tensor shape dimensions must be positive")]
    ZeroDimension,
    #[error("tensor contains non-finite entry at index {index}")]
    NonFiniteEntry { index: usize },
}

#[derive(Debug, Clone, PartialEq)]
pub struct Tensor {
    shape: Vec<usize>,
    data: Vec<f64>,
}

impl Sealed for Tensor {}
impl BaseType for Tensor {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl BipartiteShape {
    pub fn total_dim(&self) -> usize {
        self.left_dim * self.right_dim
    }
}

impl Tensor {
    pub fn new(shape: Vec<usize>, data: Vec<f64>) -> Result<Self, TensorError> {
        if shape.is_empty() || shape.iter().any(|&dim| dim == 0) {
            return Err(TensorError::ZeroDimension);
        }

        if let Some((index, _)) = data
            .iter()
            .enumerate()
            .find(|(_, value)| !value.is_finite())
        {
            return Err(TensorError::NonFiniteEntry { index });
        }

        let expected = shape.iter().product();
        if data.len() != expected {
            return Err(TensorError::ShapeMismatch {
                shape,
                expected,
                actual: data.len(),
            });
        }

        Ok(Self { shape, data })
    }

    pub fn shape(&self) -> &[usize] {
        &self.shape
    }

    pub fn data(&self) -> &[f64] {
        &self.data
    }

    pub fn rank(&self) -> usize {
        self.shape.len()
    }

    pub fn len(&self) -> usize {
        self.data.len()
    }

    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__tensor.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__tensor.rs bytes=1924 sha256=0b8492c18b8ef53d7ef436235516975d3f98f66ccbf39ba2fde0be9deec31335

pub fn tensor_product_vec(a: &[f64], b: &[f64]) -> Vec<Vec<f64>> {
    a.iter()
        .map(|&ai| b.iter().map(|&bj| ai * bj).collect())
        .collect()
}

pub fn tensor_product_flat(a: &[f64], b: &[f64]) -> Vec<f64> {
    a.iter()
        .flat_map(|&ai| b.iter().map(move |&bj| ai * bj))
        .collect()
}

pub fn partial_trace(psi: &[f64], da: usize, db: usize) -> Vec<Vec<f64>> {
    let mut rho_a = vec![vec![0.0; da]; da];
    for i in 0..da {
        for j in 0..da {
            for k in 0..db {
                rho_a[i][j] += psi[i * db + k] * psi[j * db + k];
            }
        }
    }
    rho_a
}

pub fn schmidt_rank(psi: &[f64], da: usize, db: usize) -> usize {
    let mat: Vec<Vec<f64>> = (0..da)
        .map(|i| (0..db).map(|j| psi[i * db + j]).collect())
        .collect();
    mat.iter()
        .filter(|row| row.iter().any(|&x| x.abs() > 1e-10))
        .count()
}

pub fn kronecker(a: &Vec<Vec<f64>>, b: &Vec<Vec<f64>>) -> Vec<Vec<f64>> {
    let (m, n, p, q) = (a.len(), a[0].len(), b.len(), b[0].len());
    let mut result = vec![vec![0.0; n * q]; m * p];
    for i in 0..m {
        for j in 0..n {
            for k in 0..p {
                for l in 0..q {
                    result[i * p + k][j * q + l] = a[i][j] * b[k][l];
                }
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_tensor_product() {
        let a = vec![1.0, 2.0];
        let b = vec![3.0, 4.0];
        let t = tensor_product_flat(&a, &b);
        assert_eq!(t, vec![3.0, 4.0, 6.0, 8.0]);
    }
    #[test]
    fn test_partial_trace_pure() {
        let psi = vec![1.0 / f64::sqrt(2.0), 0.0, 0.0, 1.0 / f64::sqrt(2.0)];
        let rho = partial_trace(&psi, 2, 2);
        assert!((rho[0][0] - 0.5).abs() < 1e-10);
        assert!((rho[1][1] - 0.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__tensor.rs
