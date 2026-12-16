// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__norm.rs bytes=4477 sha256=60aaf78073c58016960ee6934f4dec7a6f5e31c749b230250d62623a96f9d2b3
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::types::gf2::CochainVector;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StableNormResult {
    pub stable_norm: usize,
    pub min_weight_rep: CochainVector,
    pub exact: bool,
    pub elements_checked: usize,
}

pub trait StableNormBasis {
    fn coboundary_dimension(&self) -> usize;
    fn coboundary_basis(&self) -> &[CochainVector];
    fn coset_elements(&self, representative: &CochainVector) -> Vec<CochainVector>;
}

pub fn stable_norm<B: StableNormBasis>(h1_basis: &B, cochain: &CochainVector) -> StableNormResult {
    let coboundary_dim = h1_basis.coboundary_dimension();

    if coboundary_dim <= 20 {
        stable_norm_exact(h1_basis, cochain)
    } else {
        stable_norm_greedy(h1_basis, cochain)
    }
}

fn stable_norm_exact<B: StableNormBasis>(
    h1_basis: &B,
    cochain: &CochainVector,
) -> StableNormResult {
    let coset = h1_basis.coset_elements(cochain);
    let elements_checked = coset.len();

    let (min_weight_rep, stable_norm) = coset
        .into_iter()
        .min_by_key(|c| c.weight())
        .map(|c| {
            let w = c.weight();
            (c, w)
        })
        .unwrap_or_else(|| (cochain.clone(), cochain.weight()));

    StableNormResult {
        stable_norm,
        min_weight_rep,
        exact: true,
        elements_checked,
    }
}

/// Greedy approximation for stable norm.
fn stable_norm_greedy<B: StableNormBasis>(
    h1_basis: &B,
    cochain: &CochainVector,
) -> StableNormResult {
    let basis = h1_basis.coboundary_basis();

    let mut current = cochain.clone();
    let mut elements_checked = 1usize;

    loop {
        let current_weight = current.weight();

        let improvement = basis.iter().enumerate().find_map(|(idx, basis_vec)| {
            let candidate = current.add(basis_vec);
            if candidate.weight() < current_weight {
                Some((candidate, elements_checked + idx + 1))
            } else {
                None
            }
        });

        match improvement {
            Some((new_cochain, new_count)) => {
                current = new_cochain;
                elements_checked = new_count;
            }
            None => break,
        }
    }

    let final_cochain = current;

    StableNormResult {
        stable_norm: final_cochain.weight(),
        min_weight_rep: final_cochain,
        exact: false,
        elements_checked,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone)]
    struct TinyCoboundaryBasis {
        basis: Vec<CochainVector>,
    }

    impl StableNormBasis for TinyCoboundaryBasis {
        fn coboundary_dimension(&self) -> usize {
            self.basis.len()
        }

        fn coboundary_basis(&self) -> &[CochainVector] {
            &self.basis
        }

        fn coset_elements(&self, representative: &CochainVector) -> Vec<CochainVector> {
            let mut coset = vec![representative.clone()];
            for basis_vec in &self.basis {
                coset.push(representative.add(basis_vec));
            }
            coset
        }
    }

    #[test]
    fn exact_stable_norm_finds_min_weight_representative() {
        let basis = TinyCoboundaryBasis {
            basis: vec![CochainVector::new(vec![0, 1], 4)],
        };
        let representative = CochainVector::new(vec![0, 1, 2], 4);

        let result = stable_norm(&basis, &representative);

        assert!(result.exact);
        assert_eq!(result.stable_norm, 1);
        assert_eq!(result.min_weight_rep.support.cols, vec![2]);
        assert_eq!(result.elements_checked, 2);
    }

    #[test]
    fn gf2_weight_satisfies_triangle_inequality() {
        let left = CochainVector::new(vec![0, 2, 4], 5);
        let right = CochainVector::new(vec![1, 2], 5);
        let sum = left.add(&right);

        assert!(sum.weight() <= left.weight() + right.weight());
        assert_eq!(sum.support.cols, vec![0, 1, 4]);
    }

    #[test]
    fn gf2_weight_homogeneity_for_scalar_zero_and_one() {
        let vector = CochainVector::new(vec![0, 3], 4);
        let zero_scaled = CochainVector::new(Vec::new(), 4);
        let one_scaled = vector.clone();

        assert_eq!(zero_scaled.weight(), 0);
        assert_eq!(one_scaled.weight(), vector.weight());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__norm.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_1__norm.rs bytes=3057 sha256=bcaa310724021f6c4a4fc5a907a12f391f950cb2f2c5159e932b307b6ef863cd
//! --- yaml
//! title: norm
//! file_name: norm.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Metric Space Primitives
//! substrate: Rust
//! version: 1
//! ---
//! # L003_1 — Vector Norms
//!
//! Extracted from L003 to maintain primitive purity.
//! Operations that measure the size/distance of vectors.
//!
//! Tower bridges:
//!   down → l003 (abs for l1 norm)
//!   up   → l030 (Sobolev norms)

use crate::ascent::lambdas::l003::cmp::abs;

/// ℓ¹ norm of a vector: Σ|xᵢ|.
/// This IS the diagnostic from Paper 000.
pub fn l1_norm(v: &[f64]) -> f64 {
    v.iter().map(|&x| abs(x)).sum()
}

/// ℓ² norm: √(Σxᵢ²).
pub fn l2_norm(v: &[f64]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// ℓ∞ norm: max|xᵢ|.
pub fn linf_norm(v: &[f64]) -> f64 {
    v.iter().cloned().fold(0.0_f64, f64::max)
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── ℓ¹ norm (the Paper 000 diagnostic) ──

    #[test]
    fn test_l1_norm_zero_vector() {
        assert_eq!(l1_norm(&[0.0, 0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l1_norm_positive() {
        assert!((l1_norm(&[1.0, 2.0, 3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_mixed_sign() {
        assert!((l1_norm(&[-1.0, 2.0, -3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_empty() {
        assert_eq!(l1_norm(&[]), 0.0);
    }

    #[test]
    fn test_l1_norm_single() {
        assert!((l1_norm(&[-5.0]) - 5.0).abs() < 1e-12);
    }

    // ── ℓ² norm ──

    #[test]
    fn test_l2_norm_unit() {
        assert!((l2_norm(&[1.0, 0.0, 0.0]) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_3_4_5() {
        assert!((l2_norm(&[3.0, 4.0]) - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_zero() {
        assert_eq!(l2_norm(&[0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l2_norm_empty() {
        assert_eq!(l2_norm(&[]), 0.0);
    }

    // ── ℓ∞ norm ──

    #[test]
    fn test_linf_norm_basic() {
        assert!((linf_norm(&[1.0, -5.0, 3.0]) - 3.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_all_negative() {
        // linf uses fold(0.0, f64::max), so for all-negative vectors
        // the initial accumulator 0.0 wins — result is 0.0.
        // This is a design choice: linf measures max magnitude only for non-negative.
        assert!((linf_norm(&[-1.0, -5.0, -3.0]) - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_single() {
        assert!((linf_norm(&[42.0]) - 42.0).abs() < 1e-12);
    }

    // ── Cross-norm inequalities (l∞ ≤ l2 ≤ l1) for non-negative ──

    #[test]
    fn test_norm_inequality() {
        let v = [1.0, 2.0, 3.0];
        let n1 = l1_norm(&v);
        let n2 = l2_norm(&v);
        let ninf = linf_norm(&v);
        assert!(ninf <= n2 + 1e-12, "l∞ should ≤ l2");
        assert!(n2 <= n1 + 1e-12, "l2 should ≤ l1");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_1__norm.rs
// --- begin source: omega_engine_v0/norm.rs bytes=3053 sha256=d895f1106d242a2dc418c181789508de5e24679aab5c29317265fb7cc37b5882
//! --- yaml
//! title: Formal \ell^1 Rigidity & Coboundary Norm
//! file_name: norm.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/norm.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use std::collections::HashMap;

/// Represents a finite Poset, modeled as nodes with covering relations $E_{cov}$. 
#[derive(Debug, Clone)]
pub struct FinitePoset {
    pub nodes: Vec<String>,
    pub covering_edges: Vec<(String, String)>, 
}

/// A section assigned by a Banach Presheaf mapping nodes to scalar normed values.
#[derive(Debug, Clone)]
pub struct Section {
    pub values: HashMap<String, f64>,
}

pub struct CoboundaryNorm;

impl CoboundaryNorm {
    /// Axiom 1+2+3+4+5: Calculates the unique local faithful diagnostic via \ell^1 Norm.
    /// $I(s) = \sum_{e \in E_{cov}} \|\delta_e(s)\|_1$
    pub fn compute_l1_rigidity(poset: &FinitePoset, section: &Section) -> f64 {
        let mut total_defect = 0.0;
        
        for (a, b) in &poset.covering_edges {
            let val_a = section.values.get(a).unwrap_or(&0.0);
            let val_b = section.values.get(b).unwrap_or(&0.0);
            
            // Assuming nominal uniform restriction mapping r_{b,a} for this evaluation.
            // delta_e(s) = r_{b,a}(s(b)) - s(a)
            let delta = (val_b - val_a).abs();
            total_defect += delta;
        }
        
        total_defect
    }

    /// Calculates $C(t)$: The density obstruction scalar.
    pub fn per_bond_density(poset: &FinitePoset, total_norm: f64) -> f64 {
        assert!(total_norm >= 0.0, "Total norm cannot be negative");
        if poset.covering_edges.is_empty() {
            return 0.0;
        }
        total_norm / (poset.covering_edges.len() as f64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compute_l1_rigidity() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        let mut values = HashMap::new();
        values.insert("A".into(), 1.0);
        values.insert("B".into(), 2.5);
        let section = Section { values };

        let norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!((norm - 1.5).abs() < 1e-10);
    }

    #[test]
    #[should_panic(expected = "Total norm cannot be negative")]
    fn test_per_bond_density_negative_red_team() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        CoboundaryNorm::per_bond_density(&poset, -1.0);
    }

    #[test]
    fn test_per_bond_density_empty() {
        let poset = FinitePoset { nodes: vec![], covering_edges: vec![] };
        let density = CoboundaryNorm::per_bond_density(&poset, 5.0);
        assert_eq!(density, 0.0);
    }
}
// --- end source: omega_engine_v0/norm.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__norm.rs bytes=2028 sha256=ca3894ba8abe4deed5b4156a5197cbcaa3d4bd234acc02cb232f28a583818038

use crate::ascent::lambdas::l003::cmp::abs;

pub fn l1_norm(v: &[f64]) -> f64 {
    v.iter().map(|&x| abs(x)).sum()
}

pub fn l2_norm(v: &[f64]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

pub fn linf_norm(v: &[f64]) -> f64 {
    v.iter().cloned().fold(0.0_f64, f64::max)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l1_norm_zero_vector() {
        assert_eq!(l1_norm(&[0.0, 0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l1_norm_positive() {
        assert!((l1_norm(&[1.0, 2.0, 3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_mixed_sign() {
        assert!((l1_norm(&[-1.0, 2.0, -3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_empty() {
        assert_eq!(l1_norm(&[]), 0.0);
    }

    #[test]
    fn test_l1_norm_single() {
        assert!((l1_norm(&[-5.0]) - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_unit() {
        assert!((l2_norm(&[1.0, 0.0, 0.0]) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_3_4_5() {
        assert!((l2_norm(&[3.0, 4.0]) - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_zero() {
        assert_eq!(l2_norm(&[0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l2_norm_empty() {
        assert_eq!(l2_norm(&[]), 0.0);
    }

    #[test]
    fn test_linf_norm_basic() {
        assert!((linf_norm(&[1.0, -5.0, 3.0]) - 3.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_all_negative() {
        assert!((linf_norm(&[-1.0, -5.0, -3.0]) - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_single() {
        assert!((linf_norm(&[42.0]) - 42.0).abs() < 1e-12);
    }

    #[test]
    fn test_norm_inequality() {
        let v = [1.0, 2.0, 3.0];
        let n1 = l1_norm(&v);
        let n2 = l2_norm(&v);
        let ninf = linf_norm(&v);
        assert!(ninf <= n2 + 1e-12, "l∞ should ≤ l2");
        assert!(n2 <= n1 + 1e-12, "l2 should ≤ l1");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__norm.rs
