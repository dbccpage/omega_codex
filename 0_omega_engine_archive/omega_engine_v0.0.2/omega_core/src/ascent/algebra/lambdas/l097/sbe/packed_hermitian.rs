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
