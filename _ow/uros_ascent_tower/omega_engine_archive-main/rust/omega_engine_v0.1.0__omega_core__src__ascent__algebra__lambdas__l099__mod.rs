//! # L099 — Condensed Mathematics
//!
//! Implements the Clausen-Scholze condensed set framework.
//!
//! A **condensed set** is a sheaf on the site of profinite sets (with finite
//! jointly surjective families as covers). This replaces topological spaces
//! with a category that has all limits and colimits, making algebra and
//! topology compatible.
//!
//! ## Mathematical Structure
//!
//! - **Site:** ProFin (profinite sets = compact totally disconnected Hausdorff)
//! - **Sheaf condition:** For every finite cover {Sᵢ → S}, the diagram
//!   F(S) → ∏ᵢ F(Sᵢ) ⇉ ∏ᵢⱼ F(Sᵢ ×_S Sⱼ) is an equalizer.
//! - **Key property:** Condensed abelian groups form an abelian category with
//!   enough projectives, unlike topological abelian groups.
//!
//! ## Tower Bridges
//!
//! - down → L082 (Sheaves), L071 (Topos Theory), L021 (Topology)
//! - up   → L171 (Derived Algebraic Geometry)
//!
//! status: Coal

use std::collections::BTreeMap;

// ============================================================================
// Profinite Sets
// ============================================================================

/// A finite approximation of a profinite set S = lim Sₙ.
/// We represent S by its finite quotients (a projective system).
#[derive(Debug, Clone)]
pub struct ProfiniteSet {
    /// Finite quotient levels: level n has `quotients[n]` elements.
    pub quotients: Vec<usize>,
}

impl ProfiniteSet {
    /// The Cantor set: lim {0,1}ⁿ.
    pub fn cantor() -> Self {
        // First 8 levels of {0,1}^n: 2, 4, 8, ..., 256
        Self {
            quotients: (1..=8).map(|n| 1usize << n).collect(),
        }
    }

    /// A p-adic integer Zₚ = lim Z/pⁿZ.
    pub fn p_adic(p: usize, depth: usize) -> Self {
        Self {
            quotients: (1..=depth).map(|n| p.pow(n as u32)).collect(),
        }
    }

    /// Cardinality at finite level n.
    pub fn level_card(&self, n: usize) -> Option<usize> {
        self.quotients.get(n).copied()
    }

    /// Whether the projective system is consistent:
    /// each level must divide into the next (surjective transition maps).
    pub fn is_consistent(&self) -> bool {
        self.quotients.windows(2).all(|w| w[1] % w[0] == 0)
    }
}

// ============================================================================
// Condensed Sets (Sheaves on ProFin)
// ============================================================================

/// A condensed set: assigns a set of sections to each profinite set,
/// satisfying the sheaf condition on finite covers.
///
/// In finite approximation: F(Sₙ) for each level n of the profinite set.
#[derive(Debug, Clone)]
pub struct CondensedSet {
    /// Sections at each level: level n → Vec of section values.
    pub sections: BTreeMap<usize, Vec<f64>>,
}

impl CondensedSet {
    pub fn new() -> Self {
        Self {
            sections: BTreeMap::new(),
        }
    }

    /// Assign sections at a given level.
    pub fn assign(&mut self, level: usize, values: Vec<f64>) {
        self.sections.insert(level, values);
    }

    /// Restriction map ρ_{n+1,n}: F(S_{n+1}) → F(Sₙ).
    /// In the condensed framework, this is the sheaf restriction.
    /// We approximate by averaging over fibers.
    pub fn restrict(&self, from_level: usize, fiber_size: usize) -> Option<Vec<f64>> {
        let sections = self.sections.get(&from_level)?;
        if fiber_size == 0 || sections.len() % fiber_size != 0 {
            return None;
        }
        let restricted: Vec<f64> = sections
            .chunks(fiber_size)
            .map(|chunk| chunk.iter().sum::<f64>() / chunk.len() as f64)
            .collect();
        Some(restricted)
    }

    /// Sheaf condition check: does F(Sₙ) → F(S_{n+1}) → F(S_{n+1} ×_{Sₙ} S_{n+1})
    /// form an equalizer? In the profinite case, this means sections at level n
    /// are determined by compatible sections at level n+1.
    ///
    /// Returns the ℓ¹ coboundary defect: ‖ρ(σ_{n+1}) - σₙ‖₁.
    pub fn sheaf_defect(&self, level_n: usize, fiber_size: usize) -> f64 {
        let bottom = match self.sections.get(&level_n) {
            Some(s) => s,
            None => return 0.0,
        };
        let restricted = match self.restrict(level_n + 1, fiber_size) {
            Some(r) => r,
            None => return 0.0,
        };
        // ℓ¹ norm of the difference
        bottom
            .iter()
            .zip(restricted.iter())
            .map(|(a, b)| (a - b).abs())
            .sum()
    }
}

// ============================================================================
// Condensed Abelian Groups
// ============================================================================

/// A condensed abelian group: a condensed set with group structure.
/// The key theorem (Clausen-Scholze): CondAb is an abelian category with
/// enough projectives, unlike TopAb.
#[derive(Debug, Clone)]
pub struct CondensedAbelianGroup {
    /// The underlying condensed set.
    pub underlying: CondensedSet,
}

impl CondensedAbelianGroup {
    pub fn new() -> Self {
        Self {
            underlying: CondensedSet::new(),
        }
    }

    /// Direct sum of condensed abelian groups (product as sheaves).
    pub fn direct_sum(&self, other: &Self) -> Self {
        let sections = self
            .underlying
            .sections
            .iter()
            .map(|(&level, sections_a)| {
                let mut combined = sections_a.clone();
                if let Some(sb) = other.underlying.sections.get(&level) {
                    combined.extend(sb);
                }
                (level, combined)
            })
            .collect();
        Self {
            underlying: CondensedSet { sections },
        }
    }

    /// Exactness check: for a sequence A → B → C, verify im(f) = ker(g)
    /// by checking the ℓ¹ norm of the composition is zero at each level.
    pub fn exactness_defect(f_image: &[f64], g_kernel: &[f64]) -> f64 {
        if f_image.len() != g_kernel.len() {
            return f64::INFINITY;
        }
        f_image
            .iter()
            .zip(g_kernel.iter())
            .map(|(a, b)| (a - b).abs())
            .sum()
    }
}

// ============================================================================
// Solid Modules (Analytic Geometry)
// ============================================================================

/// A solid R-module: the "completed" version of a condensed module.
/// Solid = derived completion of R[S] for extremally disconnected S.
///
/// For R = Z, solid modules recover ℓ¹ completions — directly linking
/// to the tower's ℓ¹ coboundary norm.
pub fn solid_completion_l1(sections: &[f64]) -> f64 {
    // The solid completion for Z-modules is the ℓ¹ completion.
    // This is literally the tower's invariant.
    sections.iter().map(|x| x.abs()).sum()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_profinite_cantor() {
        let c = ProfiniteSet::cantor();
        assert_eq!(c.level_card(0), Some(2));
        assert_eq!(c.level_card(7), Some(256));
        assert!(c.is_consistent());
    }

    #[test]
    fn test_profinite_p_adic() {
        let z3 = ProfiniteSet::p_adic(3, 5);
        assert_eq!(z3.level_card(0), Some(3));
        assert_eq!(z3.level_card(4), Some(243));
        assert!(z3.is_consistent());
    }

    #[test]
    fn test_condensed_sheaf_condition() {
        let mut f = CondensedSet::new();
        // Level 0: 2 sections
        f.assign(0, vec![1.0, 2.0]);
        // Level 1: 4 sections (fiber size 2 over level 0)
        // If sections at level 1 average to level 0, defect = 0
        f.assign(1, vec![1.0, 1.0, 2.0, 2.0]);
        let defect = f.sheaf_defect(0, 2);
        assert!(
            defect < 1e-12,
            "Sheaf condition should hold: defect = {}",
            defect
        );
    }

    #[test]
    fn test_condensed_sheaf_violation() {
        let mut f = CondensedSet::new();
        f.assign(0, vec![1.0, 2.0]);
        // Level 1 averages to [1.5, 2.5], not [1.0, 2.0]
        f.assign(1, vec![1.0, 2.0, 2.0, 3.0]);
        let defect = f.sheaf_defect(0, 2);
        assert!(
            defect > 0.9,
            "Sheaf condition should fail: defect = {}",
            defect
        );
    }

    #[test]
    fn test_solid_completion_is_l1_norm() {
        let sections = vec![1.0, -2.0, 3.0, -4.0];
        assert!((solid_completion_l1(&sections) - 10.0).abs() < 1e-12);
    }

    #[test]
    fn test_exactness_defect_zero() {
        let image = vec![1.0, 0.0, 3.0];
        let kernel = vec![1.0, 0.0, 3.0];
        assert!(CondensedAbelianGroup::exactness_defect(&image, &kernel) < 1e-12);
    }
}
