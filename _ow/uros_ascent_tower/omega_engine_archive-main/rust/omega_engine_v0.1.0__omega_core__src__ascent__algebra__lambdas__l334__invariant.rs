//! # L334 — Loom Invariant (Global Section Existence / H¹ Checker)
//!
//! The Loom Invariant checks whether local compositions glue into a
//! globally coherent cloth. This is the H¹ obstruction checker specific
//! to The Loom's composition sheaf.
//!
//! ## Sheaf-theoretic formulation
//! Given a cover {Uᵢ} of the composition space and local sections
//! sᵢ ∈ F(Uᵢ), the gluing condition requires:
//! ```text
//! sᵢ|_{Uᵢ∩Uⱼ} = sⱼ|_{Uᵢ∩Uⱼ} for all i,j
//! ```
//!
//! If this fails, there is an H¹ obstruction — a cohomological tear.
//! The Loom Invariant detects these tears and reports them.
//!
//! ## ℓ¹ obstruction norm
//! ```text
//! ‖δ‖₁ = Σ_{i<j} |sᵢ|_{Uᵢ∩Uⱼ} - sⱼ|_{Uᵢ∩Uⱼ}|
//! ```
//! If ‖δ‖₁ = 0, the local sections glue globally.
//!
//! ## Tower bridges
//! ```text
//! down → L089 (Sheaf Theory), L329 (Shuttle), L330 (Tension)
//! up   → L335 (Cloth)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

/// A local section: a composition defined on a subset of the composition space.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LocalSection {
    /// The lambdas involved in this local composition.
    pub lambdas: Vec<LambdaId>,
    /// The section values (abstract numerical representation).
    pub values: Vec<f64>,
    /// The open set index this section lives on.
    pub region: usize,
}

/// An overlap between two regions and the measured discrepancy.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OverlapData {
    pub region_i: usize,
    pub region_j: usize,
    /// ℓ¹ discrepancy on the overlap: |sᵢ - sⱼ|.
    pub discrepancy: f64,
}

/// The verdict of the Loom Invariant checker.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LoomVerdict {
    /// Global section exists. ‖δ‖₁ = 0.
    Valid { l1_norm: f64 },
    /// H¹ tear detected. Global section cannot exist.
    H1Tear {
        l1_norm: f64,
        tears: Vec<OverlapData>,
    },
}

/// The Loom Invariant: I: Γ(Comp, U) → {VALID, H¹_TEAR}.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoomInvariant {
    /// Tolerance for numerical zero in overlap discrepancy.
    pub tolerance: f64,
}

impl LoomInvariant {
    pub fn new(tolerance: f64) -> Self {
        Self { tolerance }
    }

    /// Compute the overlap discrepancy between two local sections.
    ///
    /// Uses ℓ¹ norm of the difference of shared values.
    pub fn overlap_discrepancy(&self, s_i: &LocalSection, s_j: &LocalSection) -> f64 {
        // Find shared lambdas (the intersection Uᵢ ∩ Uⱼ)
        let mut discrepancy = 0.0;
        for (idx_i, lambda_i) in s_i.lambdas.iter().enumerate() {
            for (idx_j, lambda_j) in s_j.lambdas.iter().enumerate() {
                if lambda_i == lambda_j {
                    // Same lambda appears in both sections — check values match
                    if idx_i < s_i.values.len() && idx_j < s_j.values.len() {
                        discrepancy += (s_i.values[idx_i] - s_j.values[idx_j]).abs();
                    }
                }
            }
        }
        discrepancy
    }

    /// Check the gluing condition across all pairs of local sections.
    ///
    /// Returns VALID if all overlaps are below tolerance, H1_TEAR otherwise.
    pub fn check(&self, sections: &[LocalSection]) -> LoomVerdict {
        let mut total_norm = 0.0;
        let mut tears = Vec::new();

        for i in 0..sections.len() {
            for j in (i + 1)..sections.len() {
                let disc = self.overlap_discrepancy(&sections[i], &sections[j]);
                total_norm += disc;

                if disc > self.tolerance {
                    tears.push(OverlapData {
                        region_i: sections[i].region,
                        region_j: sections[j].region,
                        discrepancy: disc,
                    });
                }
            }
        }

        if tears.is_empty() {
            LoomVerdict::Valid {
                l1_norm: total_norm,
            }
        } else {
            LoomVerdict::H1Tear {
                l1_norm: total_norm,
                tears,
            }
        }
    }
}

impl Default for LoomInvariant {
    fn default() -> Self {
        Self::new(1e-10)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_gluing() {
        let checker = LoomInvariant::default();
        let s1 = LocalSection {
            lambdas: vec![LambdaId(1), LambdaId(5)],
            values: vec![1.0, 2.0],
            region: 0,
        };
        let s2 = LocalSection {
            lambdas: vec![LambdaId(5), LambdaId(10)],
            values: vec![2.0, 3.0], // s2's value for L5 = 2.0 = s1's value for L5
            region: 1,
        };

        match checker.check(&[s1, s2]) {
            LoomVerdict::Valid { l1_norm } => assert!(l1_norm < 1e-9),
            LoomVerdict::H1Tear { .. } => panic!("Expected valid gluing"),
        }
    }

    #[test]
    fn test_h1_tear() {
        let checker = LoomInvariant::default();
        let s1 = LocalSection {
            lambdas: vec![LambdaId(1), LambdaId(5)],
            values: vec![1.0, 2.0],
            region: 0,
        };
        let s2 = LocalSection {
            lambdas: vec![LambdaId(5), LambdaId(10)],
            values: vec![999.0, 3.0], // s2's value for L5 ≠ s1's value for L5
            region: 1,
        };

        match checker.check(&[s1, s2]) {
            LoomVerdict::H1Tear { tears, .. } => {
                assert_eq!(tears.len(), 1);
                assert!(tears[0].discrepancy > 0.0);
            }
            LoomVerdict::Valid { .. } => panic!("Expected H¹ tear"),
        }
    }

    #[test]
    fn test_no_overlap() {
        let checker = LoomInvariant::default();
        let s1 = LocalSection {
            lambdas: vec![LambdaId(1), LambdaId(2)],
            values: vec![1.0, 2.0],
            region: 0,
        };
        let s2 = LocalSection {
            lambdas: vec![LambdaId(3), LambdaId(4)],
            values: vec![3.0, 4.0],
            region: 1,
        };

        // No shared lambdas → trivially valid
        match checker.check(&[s1, s2]) {
            LoomVerdict::Valid { .. } => {}
            LoomVerdict::H1Tear { .. } => panic!("Expected valid (no overlap)"),
        }
    }
}
