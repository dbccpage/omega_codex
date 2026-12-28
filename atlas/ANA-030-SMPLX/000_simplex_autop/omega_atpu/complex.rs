//! Finite abstract simplicial complexes and their integer boundary matrices.
//!
//! A simplex is a strictly increasing vertex list. The complex is the face
//! closure of the supplied facets. `boundary(k)` is the matrix of
//! `d_k : C_k -> C_{k-1}` in the lexicographic bases, with
//! `d_k [v_0 .. v_k] = sum_i (-1)^i [v_0 .. ^v_i .. v_k]`.

use crate::error::{AtpuError, RefusalReason};
use crate::matrix::IntMatrix;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub type Simplex = Vec<u32>;

/// Largest facet size accepted. Closure of a facet with `n` vertices has `2^n - 1` faces.
pub const MAX_FACET_VERTICES: usize = 20;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimplicialComplex {
    /// `by_dim[k]` holds the k-simplices, sorted lexicographically, without repeats.
    pub by_dim: Vec<Vec<Simplex>>,
}

/// Sort a vertex list and refuse it if it is empty or repeats a vertex.
///
/// The length is admitted first, against [`MAX_FACET_VERTICES`], from the
/// input's length alone: an oversized list is never copied, sorted, or echoed
/// into the error.
pub fn normalise_simplex(s: &[u32]) -> Result<Simplex, AtpuError> {
    if s.len() > MAX_FACET_VERTICES {
        return Err(AtpuError::BudgetExhausted {
            resource: "facet_vertices".into(),
            limit: MAX_FACET_VERTICES as u64,
            required: s.len() as u64,
        });
    }
    let mut v = s.to_vec();
    v.sort_unstable();
    let before = v.len();
    v.dedup();
    if v.is_empty() || v.len() != before {
        return Err(RefusalReason::MalformedSimplex {
            simplex: s.to_vec(),
        }
        .into());
    }
    Ok(v)
}

impl SimplicialComplex {
    /// Face closure of `facets`, refusing if it would exceed `max_cells` simplices.
    pub fn from_facets(facets: &[Vec<u32>], max_cells: usize) -> Result<Self, AtpuError> {
        // Every listed facet is processed, so the list length is admitted too:
        // a list longer than the cell budget is refused before any of it is read.
        if facets.len() > max_cells {
            return Err(AtpuError::BudgetExhausted {
                resource: "cells".into(),
                limit: max_cells as u64,
                required: facets.len() as u64,
            });
        }
        let mut sets: Vec<BTreeSet<Simplex>> = Vec::new();
        let mut total: u64 = 0;
        for f in facets {
            let f = normalise_simplex(f)?;
            let n = f.len();
            for mask in 1u32..(1u32 << n) {
                let face: Simplex = (0..n)
                    .filter(|i| mask & (1 << i) != 0)
                    .map(|i| f[i])
                    .collect();
                let d = face.len() - 1;
                while sets.len() <= d {
                    sets.push(BTreeSet::new());
                }
                if sets[d].insert(face) {
                    total += 1;
                    if total > max_cells as u64 {
                        return Err(AtpuError::BudgetExhausted {
                            resource: "cells".into(),
                            limit: max_cells as u64,
                            required: total,
                        });
                    }
                }
            }
        }
        Ok(Self {
            by_dim: sets.into_iter().map(|s| s.into_iter().collect()).collect(),
        })
    }

    /// Dimension, or `None` for the empty complex.
    pub fn dim(&self) -> Option<usize> {
        self.by_dim.len().checked_sub(1)
    }

    pub fn count(&self, k: usize) -> usize {
        self.by_dim.get(k).map_or(0, Vec::len)
    }

    pub fn counts(&self) -> Vec<usize> {
        self.by_dim.iter().map(Vec::len).collect()
    }

    pub fn index_of(&self, s: &[u32]) -> Option<usize> {
        let d = s.len().checked_sub(1)?;
        self.by_dim
            .get(d)?
            .binary_search_by(|x| x.as_slice().cmp(s))
            .ok()
    }

    /// Shape of `d_k` without building it: `(count(k-1), count(k))`.
    pub fn boundary_shape(&self, k: usize) -> (usize, usize) {
        (k.checked_sub(1).map_or(0, |j| self.count(j)), self.count(k))
    }

    /// Matrix of `d_k`, shape `count(k-1) x count(k)`. Requires `1 <= k <= dim`.
    pub fn boundary(&self, k: usize) -> Result<IntMatrix, RefusalReason> {
        let dim = self.dim().unwrap_or(0);
        if k == 0 || k > dim {
            return Err(RefusalReason::DegreeOutOfRange { k, dim });
        }
        let rows = self.count(k - 1);
        let cols = self.count(k);
        let mut m = IntMatrix::zeros(rows, cols);
        for (j, s) in self.by_dim[k].iter().enumerate() {
            for i in 0..s.len() {
                let mut face = s.clone();
                face.remove(i);
                // The complex is face-closed by construction, so the face is present.
                let r = self
                    .index_of(&face)
                    .ok_or_else(|| RefusalReason::MalformedSimplex { simplex: s.clone() })?;
                m.set(r, j, if i % 2 == 0 { 1 } else { -1 });
            }
        }
        Ok(m)
    }
}
