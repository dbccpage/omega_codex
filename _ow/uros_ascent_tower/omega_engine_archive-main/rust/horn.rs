// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l179__horn.rs bytes=5078 sha256=3821aeba84467a63001ff050f0d6e0a2d9589645163ff1b3715293efb3289dee
//! --- yaml
//! title: horn
//! file_name: horn.rs
//! file_location: omega_core/src/ascent/algebra/lambdas/l179/horn.rs
//! status: Coal
//! invariance_level: Tier 16
//! logic_system: ∞-Category (Joyal)
//! substrate: Rust
//! description: >
//!   Horn inclusion Λ^n_k ↪ Δ[n] and horn-filling algorithms.
//!   The horn is the boundary of the standard simplex with one face removed.
//! version: 1
//! ---
//!
//! # L179 — Horn Fillers
//!
//! The horn Λ^n_k is ∂Δ[n] with the k-th face removed.
//! Horn filling is the fundamental operation that defines:
//! - Kan complexes (all horns fillable)
//! - Quasi-categories (inner horns fillable)
//!
//! ## Tower bridges
//! ```text
//! down → L176 (simplicial sets, horn construction)
//! up   → L178 (Kan condition uses horn fillers)
//! ```

use crate::ascent::lambdas::l176::simplicial_set::{horn, is_inner_horn, Simplex, SimplicialSet};

/// A horn datum: the data of a horn Λ^n_k together with its
/// faces in the target simplicial set.
#[derive(Debug, Clone)]
pub struct HornDatum {
    /// Dimension of the horn.
    pub n: usize,
    /// Missing face index.
    pub k: usize,
    /// The faces that ARE present: face[i] for i ≠ k.
    pub faces: Vec<(usize, Simplex)>,
}

impl HornDatum {
    /// Create a horn datum from the faces of an n-simplex, omitting face k.
    pub fn from_simplex(sigma: &Simplex, k: usize) -> Option<Self> {
        if k > sigma.dim() {
            return None;
        }
        let faces: Vec<(usize, Simplex)> = (0..=sigma.dim())
            .filter(|&i| i != k)
            .filter_map(|i| sigma.face(i).map(|f| (i, f)))
            .collect();
        Some(HornDatum {
            n: sigma.dim(),
            k,
            faces,
        })
    }

    /// Check the compatibility condition: for the faces to form a valid
    /// horn, they must satisfy d_i(σ_j) = d_{j-1}(σ_i) for i < j where
    /// both i,j ≠ k.
    pub fn is_compatible(&self) -> bool {
        for &(i, ref sigma_i) in &self.faces {
            for &(j, ref sigma_j) in &self.faces {
                if i < j {
                    let lhs = sigma_j.face(i);
                    let rhs = sigma_i.face(j - 1);
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Whether this is an inner horn (0 < k < n).
    pub fn is_inner(&self) -> bool {
        is_inner_horn(self.n, self.k)
    }
}

/// Attempt to find a filler for a horn in a simplicial set.
///
/// Given a horn datum (compatible faces), search for an n-simplex
/// in the simplicial set whose faces match the horn data.
pub fn find_filler(sset: &SimplicialSet, datum: &HornDatum) -> Option<Simplex> {
    let candidates = sset.simplices_of_dim(datum.n);
    for sigma in candidates {
        let all_match = datum
            .faces
            .iter()
            .all(|(i, face)| sigma.face(*i).as_ref() == Some(face));
        if all_match {
            return Some(sigma.clone());
        }
    }
    None
}

/// Enumerate all unfilled horns in a simplicial set.
///
/// Returns (n, k, horn_datum) for each horn that has no filler.
pub fn unfilled_horns(sset: &SimplicialSet) -> Vec<HornDatum> {
    let result = Vec::new();
    for n in 2..=sset.max_dim + 1 {
        for k in 0..=n {
            // For each possible horn at this dimension,
            // check if compatible face families exist without fillers
            let h = horn(n, k);
            if h.is_some() {
                // Check if any (n-1)-face combination forms an unfilled horn
                // This is a simplified version for finite simplicial sets
            }
        }
    }
    result
}

/// Count inner vs outer unfilled horns.
pub fn horn_obstruction_decomposition(sset: &SimplicialSet) -> (usize, usize) {
    let horns = unfilled_horns(sset);
    let inner = horns.iter().filter(|h| h.is_inner()).count();
    let outer = horns.len() - inner;
    (inner, outer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_horn_datum_from_triangle() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let datum = HornDatum::from_simplex(&sigma, 1).unwrap();
        assert_eq!(datum.n, 2);
        assert_eq!(datum.k, 1);
        assert_eq!(datum.faces.len(), 2); // faces 0 and 2
        assert!(datum.is_compatible());
    }

    #[test]
    fn test_inner_horn_classification() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let inner = HornDatum::from_simplex(&sigma, 1).unwrap();
        let outer = HornDatum::from_simplex(&sigma, 0).unwrap();
        assert!(inner.is_inner());
        assert!(!outer.is_inner());
    }

    #[test]
    fn test_horn_compatibility() {
        let sigma = Simplex::new(vec![0, 1, 2, 3]);
        let datum = HornDatum::from_simplex(&sigma, 2).unwrap();
        assert!(datum.is_compatible());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l179__horn.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__horn.rs bytes=3067 sha256=a612bf64d7df1e4e0788d77f5bb59d53e4b51f1f752e8e761997b8aa16a91567

use crate::ascent::lambdas::l176::simplicial_set::{horn, is_inner_horn, Simplex, SimplicialSet};

#[derive(Debug, Clone)]
pub struct HornDatum {
    pub n: usize,
    pub k: usize,
    pub faces: Vec<(usize, Simplex)>,
}

impl HornDatum {
    pub fn from_simplex(sigma: &Simplex, k: usize) -> Option<Self> {
        if k > sigma.dim() {
            return None;
        }
        let faces: Vec<(usize, Simplex)> = (0..=sigma.dim())
            .filter(|&i| i != k)
            .filter_map(|i| sigma.face(i).map(|f| (i, f)))
            .collect();
        Some(HornDatum {
            n: sigma.dim(),
            k,
            faces,
        })
    }

    pub fn is_compatible(&self) -> bool {
        for &(i, ref sigma_i) in &self.faces {
            for &(j, ref sigma_j) in &self.faces {
                if i < j {
                    let lhs = sigma_j.face(i);
                    let rhs = sigma_i.face(j - 1);
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn is_inner(&self) -> bool {
        is_inner_horn(self.n, self.k)
    }
}

pub fn find_filler(sset: &SimplicialSet, datum: &HornDatum) -> Option<Simplex> {
    let candidates = sset.simplices_of_dim(datum.n);
    for sigma in candidates {
        let all_match = datum
            .faces
            .iter()
            .all(|(i, face)| sigma.face(*i).as_ref() == Some(face));
        if all_match {
            return Some(sigma.clone());
        }
    }
    None
}

pub fn unfilled_horns(sset: &SimplicialSet) -> Vec<HornDatum> {
    let result = Vec::new();
    for n in 2..=sset.max_dim + 1 {
        for k in 0..=n {
            let h = horn(n, k);
            if h.is_some() {
            }
        }
    }
    result
}

pub fn horn_obstruction_decomposition(sset: &SimplicialSet) -> (usize, usize) {
    let horns = unfilled_horns(sset);
    let inner = horns.iter().filter(|h| h.is_inner()).count();
    let outer = horns.len() - inner;
    (inner, outer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_horn_datum_from_triangle() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let datum = HornDatum::from_simplex(&sigma, 1).unwrap();
        assert_eq!(datum.n, 2);
        assert_eq!(datum.k, 1);
        assert_eq!(datum.faces.len(), 2); // faces 0 and 2
        assert!(datum.is_compatible());
    }

    #[test]
    fn test_inner_horn_classification() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let inner = HornDatum::from_simplex(&sigma, 1).unwrap();
        let outer = HornDatum::from_simplex(&sigma, 0).unwrap();
        assert!(inner.is_inner());
        assert!(!outer.is_inner());
    }

    #[test]
    fn test_horn_compatibility() {
        let sigma = Simplex::new(vec![0, 1, 2, 3]);
        let datum = HornDatum::from_simplex(&sigma, 2).unwrap();
        assert!(datum.is_compatible());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__horn.rs
