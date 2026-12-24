//! # L191 — Stable ∞-Categories
//!
//! A stable ∞-category is a pointed ∞-category where the loop functor
//! Ω: C → C is an equivalence. Equivalently: every pushout square is
//! also a pullback square (exact squares).
//!
//! Key examples:
//! - Sp (spectra) — the universal stable ∞-category
//! - D(R) (derived category of R-modules)
//! - Perf(X) (perfect complexes on X)
//!
//! The homotopy category ho(C) of a stable ∞-category is always
//! triangulated (Lurie).
//!
//! ## Tower bridges
//! ```text
//! down → L181 (quasi-categories: stable ∞-cats are quasi-categories)
//! down → L079 (A∞: stable ∞-categories are enriched over spectra)
//! up   → L192 (spectra), L193 (t-structures), L195 (K-theory)
//! ```

use serde::{Deserialize, Serialize};

/// A stable ∞-category descriptor.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StableInfinityCategory {
    pub name: String,
    /// Whether this is compactly generated.
    pub compactly_generated: bool,
    /// Generating objects (compact generators).
    pub generators: Vec<String>,
    /// Known t-structures.
    pub t_structures: Vec<String>,
}

/// An exact triangle in a stable ∞-category.
///
/// X → Y → Z → ΣX
///
/// where Σ is the suspension functor (inverse of Ω).
#[derive(Debug, Clone)]
pub struct ExactTriangle {
    pub x: String,
    pub y: String,
    pub z: String,
    /// The suspension ΣX.
    pub sigma_x: String,
}

/// The suspension functor Σ: C → C in a stable ∞-category.
///
/// Σ(X) = cofiber(X → 0) = pushout of (0 ← X → 0)
///
/// In a stable ∞-category, Σ is an equivalence with inverse Ω.
#[derive(Debug, Clone)]
pub struct SuspensionFunctor;

impl StableInfinityCategory {
    /// The stable ∞-category of spectra Sp.
    pub fn spectra() -> Self {
        Self {
            name: "Sp".to_string(),
            compactly_generated: true,
            generators: vec!["S⁰".to_string()],
            t_structures: vec!["connective/coconnective".to_string()],
        }
    }

    /// The derived ∞-category D(R) of a ring R.
    pub fn derived(ring: &str) -> Self {
        Self {
            name: format!("D({})", ring),
            compactly_generated: true,
            generators: vec![format!("{}", ring)],
            t_structures: vec!["standard".to_string()],
        }
    }

    /// Perfect complexes Perf(X) on a scheme X.
    pub fn perfect(scheme: &str) -> Self {
        Self {
            name: format!("Perf({})", scheme),
            compactly_generated: true,
            generators: vec![format!("O_{}", scheme)],
            t_structures: vec![],
        }
    }
}

impl ExactTriangle {
    pub fn new(x: &str, y: &str, z: &str) -> Self {
        Self {
            x: x.to_string(),
            y: y.to_string(),
            z: z.to_string(),
            sigma_x: format!("Σ{}", x),
        }
    }

    /// The rotated triangle: Y → Z → ΣX → ΣY.
    pub fn rotate(&self) -> ExactTriangle {
        ExactTriangle {
            x: self.y.clone(),
            y: self.z.clone(),
            z: self.sigma_x.clone(),
            sigma_x: format!("Σ{}", self.y),
        }
    }

    /// Long exact sequence in homotopy groups:
    /// ... → π_n(X) → π_n(Y) → π_n(Z) → π_{n-1}(X) → ...
    pub fn les_length(&self, max_n: usize) -> usize {
        3 * (max_n + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spectra() {
        let sp = StableInfinityCategory::spectra();
        assert!(sp.compactly_generated);
        assert_eq!(sp.generators, vec!["S⁰"]);
    }

    #[test]
    fn test_exact_triangle_rotation() {
        let t = ExactTriangle::new("X", "Y", "Z");
        let r = t.rotate();
        assert_eq!(r.x, "Y");
        assert_eq!(r.y, "Z");
        assert_eq!(r.z, "ΣX");
    }

    #[test]
    fn test_derived_category() {
        let d = StableInfinityCategory::derived("ℤ");
        assert_eq!(d.name, "D(ℤ)");
    }
}
