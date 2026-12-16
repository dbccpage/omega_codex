// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__packed_hermitian.rs bytes=8666 sha256=e599c31fc1873ab06ca480fd11a20ed607de89494e87607dcf3f416c9ea788c3
//! --- yaml
//! title: Packed Hermitian Storage
//! file_name: packed_hermitian.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/morphisms/l097/sbe/packed_hermitian.rs
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Hermitian Symmetry / Memory-Efficient Storage
//! substrate: Rust
//! ---
//!
//! Packed Hermitian matrix storage.
//!
//! Stores only the upper triangle + diagonal of a Hermitian matrix,
//! saving ~48% memory. Element (j,i) = conj((i,j)) is computed on the fly.

use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Compute packed storage index for upper triangle element (i,j) where i <= j.
///
/// Storage is row-major upper triangle including diagonal:
/// Row 0: (0,0), (0,1), ..., (0,d-1)  — d elements
/// Row 1: (1,1), (1,2), ..., (1,d-1)  — d-1 elements
/// ...
/// Row i: (i,i), (i,i+1), ..., (i,d-1) — d-i elements
fn packed_index(dim: usize, i: usize, j: usize) -> usize {
    debug_assert!(i <= j && j < dim);
    i * (2 * dim - i - 1) / 2 + j
}

/// Packed Hermitian matrix storing only upper triangle + diagonal.
///
/// For a d×d Hermitian matrix, stores d*(d+1)/2 complex elements
/// instead of d*d. Saves ~48% memory. Element (j,i) = conj((i,j))
/// is computed on the fly via Hermitian symmetry.
#[derive(Clone, Debug)]
pub struct PackedHermitian {
    pub dim: usize,
    pub data: Vec<C64>,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PackedHermitianError {
    #[error("packed Hermitian dimension must be positive")]
    ZeroDimension,
    #[error("packed Hermitian data length mismatch: expected {expected}, got {got}")]
    DataLengthMismatch { expected: usize, got: usize },
}

impl Sealed for PackedHermitian {}
impl BaseType for PackedHermitian {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl PackedHermitian {
    /// Number of elements in packed storage for dimension d.
    pub fn packed_len(dim: usize) -> usize {
        dim * (dim + 1) / 2
    }

    /// Pack a full DensityMatrix into upper-triangle storage.
    pub fn new(dim: usize, data: Vec<C64>) -> Result<Self, PackedHermitianError> {
        if dim == 0 {
            return Err(PackedHermitianError::ZeroDimension);
        }
        let expected = Self::packed_len(dim);
        if data.len() != expected {
            return Err(PackedHermitianError::DataLengthMismatch {
                expected,
                got: data.len(),
            });
        }
        Ok(Self { dim, data })
    }

    pub fn from_density_matrix(dm: &DensityMatrix) -> Self {
        let dim = dm.dim;
        let mut data = Vec::with_capacity(Self::packed_len(dim));
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data.push(dm.data[i * dim + j]);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        Self::new(dim, data).expect("packed upper-triangle length must match matrix dimension")
    }

    /// Reconstruct full DensityMatrix from packed storage.
    pub fn to_density_matrix(&self) -> DensityMatrix {
        let dim = self.dim;
        let mut data = vec![C64::ZERO; dim * dim];
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let val = self.data[packed_index(dim, i, j)];
                                    data[i * dim + j] = val;
                                    if i != j {
                                        data[j * dim + i] = val.conj();
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        DensityMatrix { dim, data }
    }

    /// Access element (i,j) with Hermitian symmetry: (j,i) = conj((i,j)).
    pub fn get(&self, i: usize, j: usize) -> C64 {
        if i <= j {
            self.data[packed_index(self.dim, i, j)]
        } else {
            self.data[packed_index(self.dim, j, i)].conj()
        }
    }

    /// Extract the real diagonal elements.
    pub fn diagonal(&self) -> Vec<f64> {
        (0..self.dim)
            .map(|i| self.data[packed_index(self.dim, i, i)].re)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_packed_len() {
        assert_eq!(PackedHermitian::packed_len(3), 6);
        assert_eq!(PackedHermitian::packed_len(4), 10);
        assert_eq!(PackedHermitian::packed_len(5), 15);
    }

    #[test]
    fn test_from_density_matrix_round_trip() {
        let dm = DensityMatrix::maximally_mixed(4);
        let packed = PackedHermitian::from_density_matrix(&dm);
        let reconstructed = packed.to_density_matrix();

        assert_eq!(dm.dim, reconstructed.dim);
        for i in 0..dm.dim {
            for j in 0..dm.dim {
                let orig = dm.data[i * dm.dim + j];
                let recon = reconstructed.data[i * reconstructed.dim + j];
                assert!((orig.re - recon.re).abs() < 1e-10);
                assert!((orig.im - recon.im).abs() < 1e-10);
            }
        }
    }

    #[test]
    fn test_get_diagonal() {
        let dm = DensityMatrix::maximally_mixed(3);
        let packed = PackedHermitian::from_density_matrix(&dm);

        for i in 0..3 {
            let val = packed.get(i, i);
            assert!((val.re - (1.0 / 3.0)).abs() < 1e-10);
            assert!(val.im.abs() < 1e-10);
        }
    }

    #[test]
    fn test_get_hermitian_symmetry() {
        let dm = DensityMatrix::maximally_mixed(3);
        let packed = PackedHermitian::from_density_matrix(&dm);

        for i in 0..3 {
            for j in 0..3 {
                let val_ij = packed.get(i, j);
                let val_ji = packed.get(j, i);
                assert!((val_ij.re - val_ji.re).abs() < 1e-10);
                assert!((val_ij.im + val_ji.im).abs() < 1e-10); // conjugate
            }
        }
    }

    #[test]
    fn test_diagonal_extraction() {
        let dm = DensityMatrix::maximally_mixed(3);
        let packed = PackedHermitian::from_density_matrix(&dm);
        assert_eq!(packed.diagonal(), vec![1.0 / 3.0; 3]);
    }

    #[test]
    fn test_packed_index_correctness() {
        assert_eq!(packed_index(3, 0, 0), 0);
        assert_eq!(packed_index(3, 0, 1), 1);
        assert_eq!(packed_index(3, 0, 2), 2);
        assert_eq!(packed_index(3, 1, 1), 3);
        assert_eq!(packed_index(3, 1, 2), 4);
        assert_eq!(packed_index(3, 2, 2), 5);
    }

    #[test]
    fn test_packed_storage_saves_memory() {
        let dim = 100;
        let full_storage = dim * dim;
        let packed_storage = PackedHermitian::packed_len(dim);

        assert!(packed_storage < full_storage);
        assert!((packed_storage as f64 / full_storage as f64 - 0.505).abs() < 0.01);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__packed_hermitian.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__packed_hermitian.rs bytes=3879 sha256=ad9013b5206eb0e1b90449eb410a02fe612e4f4f3142b16f3f2a7a51724604cc
//! Packed Hermitian matrix storage.
//!
//! Stores only the upper triangle + diagonal of a Hermitian matrix,
//! saving ~48% memory. Element (j,i) = conj((i,j)) is computed on the fly.

use super::complex::C64;

/// Compute packed storage index for upper triangle element (i,j) where i <= j.
///
/// Storage is row-major upper triangle including diagonal:
/// Row 0: (0,0), (0,1), ..., (0,d-1)  — d elements
/// Row 1: (1,1), (1,2), ..., (1,d-1)  — d-1 elements
/// ...
/// Row i: (i,i), (i,i+1), ..., (i,d-1) — d-i elements
fn packed_index(dim: usize, i: usize, j: usize) -> usize {
    debug_assert!(i <= j && j < dim);
    i * (2 * dim - i - 1) / 2 + j
}

/// Packed Hermitian matrix storing only upper triangle + diagonal.
///
/// For a d×d Hermitian matrix, stores d*(d+1)/2 complex elements
/// instead of d*d. Saves ~48% memory. Element (j,i) = conj((i,j))
/// is computed on the fly via Hermitian symmetry.
#[derive(Clone, Debug)]
pub struct PackedHermitian {
    pub dim: usize,
    pub data: Vec<C64>,
}

impl PackedHermitian {
    /// Number of elements in packed storage for dimension d.
    pub fn packed_len(dim: usize) -> usize {
        dim * (dim + 1) / 2
    }

    /// Pack a full DensityMatrix into upper-triangle storage.
    pub fn from_density_matrix(dm: &super::density_matrix::DensityMatrix) -> Self {
        let dim = dm.dim;
        let mut data = Vec::with_capacity(Self::packed_len(dim));
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data.push(dm.data[i * dim + j]);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        PackedHermitian { dim, data }
    }

    /// Reconstruct full DensityMatrix from packed storage.
    pub fn to_density_matrix(&self) -> super::density_matrix::DensityMatrix {
        let dim = self.dim;
        let mut data = vec![C64::ZERO; dim * dim];
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let val = self.data[packed_index(dim, i, j)];
                                    data[i * dim + j] = val;
                                    if i != j {
                                        data[j * dim + i] = val.conj();
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        super::density_matrix::DensityMatrix { dim, data }
    }

    /// Access element (i,j) with Hermitian symmetry: (j,i) = conj((i,j)).
    pub fn get(&self, i: usize, j: usize) -> C64 {
        if i <= j {
            self.data[packed_index(self.dim, i, j)]
        } else {
            self.data[packed_index(self.dim, j, i)].conj()
        }
    }

    /// Extract the real diagonal elements.
    pub fn diagonal(&self) -> Vec<f64> {
        (0..self.dim)
            .map(|i| self.data[packed_index(self.dim, i, i)].re)
            .collect()
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__packed_hermitian.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__packed_hermitian.rs bytes=2792 sha256=d7d48bbafaba4e87470fb147dc388c2ce0872aa300fa4c0ddb474975d9b2f291

use super::complex::C64;

fn packed_index(dim: usize, i: usize, j: usize) -> usize {
    debug_assert!(i <= j && j < dim);
    i * (2 * dim - i - 1) / 2 + j
}

#[derive(Clone, Debug)]
pub struct PackedHermitian {
    pub dim: usize,
    pub data: Vec<C64>,
}

impl PackedHermitian {
    pub fn packed_len(dim: usize) -> usize {
        dim * (dim + 1) / 2
    }

    pub fn from_density_matrix(dm: &super::density_matrix::DensityMatrix) -> Self {
        let dim = dm.dim;
        let mut data = Vec::with_capacity(Self::packed_len(dim));
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data.push(dm.data[i * dim + j]);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        PackedHermitian { dim, data }
    }

    pub fn to_density_matrix(&self) -> super::density_matrix::DensityMatrix {
        let dim = self.dim;
        let mut data = vec![C64::ZERO; dim * dim];
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let val = self.data[packed_index(dim, i, j)];
                                    data[i * dim + j] = val;
                                    if i != j {
                                        data[j * dim + i] = val.conj();
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        super::density_matrix::DensityMatrix { dim, data }
    }

    pub fn get(&self, i: usize, j: usize) -> C64 {
        if i <= j {
            self.data[packed_index(self.dim, i, j)]
        } else {
            self.data[packed_index(self.dim, j, i)].conj()
        }
    }

    pub fn diagonal(&self) -> Vec<f64> {
        (0..self.dim)
            .map(|i| self.data[packed_index(self.dim, i, i)].re)
            .collect()
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__packed_hermitian.rs
