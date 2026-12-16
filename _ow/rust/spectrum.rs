// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l192__spectrum.rs bytes=2984 sha256=16a693bbb157e4536d4fce8056ddb5ae1f00301ec755c1af7646ea4c38cd4882
//! # L192 — Spectrum Objects
//!
//! A spectrum E is a sequence of pointed spaces E_n with structure maps
//! σ: ΣE_n → E_{n+1} (or equivalently E_n → ΩE_{n+1}).
//!
//! Spectra represent generalized cohomology theories via:
//! E^n(X) = π_0 Map(Σ^∞X, Σ^n E)
//!
//! ## Tower bridges
//! ```text
//! down → L191 (stable ∞-categories: Sp is THE stable ∞-category)
//! up   → L195 (K-theory spectrum), L193 (t-structures on Sp)
//! ```

use serde::{Deserialize, Serialize};

/// A spectrum represented by its homotopy groups.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Spectrum {
    pub name: String,
    /// Homotopy groups: π_n(E) for n in some range.
    /// Stored as (degree, rank) pairs.
    pub homotopy_groups: Vec<(i32, i64)>,
    /// Whether this is a connective spectrum (π_n = 0 for n < 0).
    pub connective: bool,
}

impl Spectrum {
    /// The sphere spectrum S = Σ^∞ S⁰.
    pub fn sphere() -> Self {
        Self {
            name: "S".to_string(),
            homotopy_groups: vec![(0, 1)], // π_0(S) ≅ ℤ
            connective: true,
        }
    }

    /// The Eilenberg-MacLane spectrum HA for abelian group A.
    /// π_n(HA) = A if n = 0, else 0.
    pub fn eilenberg_maclane(group: &str, rank: i64) -> Self {
        Self {
            name: format!("H{}", group),
            homotopy_groups: vec![(0, rank)],
            connective: true,
        }
    }

    /// The suspension spectrum Σ^∞ X.
    pub fn suspension_spectrum(space: &str) -> Self {
        Self {
            name: format!("Σ^∞{}", space),
            homotopy_groups: vec![],
            connective: true,
        }
    }

    /// Shift the spectrum: (ΣE)_n = E_{n-1}.
    /// In homotopy: π_n(ΣE) = π_{n-1}(E).
    pub fn shift(&self, k: i32) -> Self {
        Self {
            name: format!("Σ^{}{}", k, self.name),
            homotopy_groups: self
                .homotopy_groups
                .iter()
                .map(|&(n, r)| (n + k, r))
                .collect(),
            connective: if k > 0 { true } else { self.connective },
        }
    }

    /// Get π_n(E).
    pub fn pi(&self, n: i32) -> i64 {
        self.homotopy_groups
            .iter()
            .find(|&&(d, _)| d == n)
            .map(|&(_, r)| r)
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sphere_spectrum() {
        let s = Spectrum::sphere();
        assert_eq!(s.pi(0), 1);
        assert!(s.connective);
    }

    #[test]
    fn test_eilenberg_maclane() {
        let hz = Spectrum::eilenberg_maclane("ℤ", 1);
        assert_eq!(hz.pi(0), 1);
        assert_eq!(hz.pi(1), 0);
    }

    #[test]
    fn test_shift() {
        let s = Spectrum::sphere();
        let s2 = s.shift(2);
        assert_eq!(s2.pi(2), 1);
        assert_eq!(s2.pi(0), 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l192__spectrum.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__spectrum.rs bytes=1987 sha256=ce1f79ecc8b427f92f9bec868485b0012b7401320c6fd900f3fdfddd456db689

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Spectrum {
    pub name: String,
    pub homotopy_groups: Vec<(i32, i64)>,
    pub connective: bool,
}

impl Spectrum {
    pub fn sphere() -> Self {
        Self {
            name: "S".to_string(),
            homotopy_groups: vec![(0, 1)], // π_0(S) ≅ ℤ
            connective: true,
        }
    }

    pub fn eilenberg_maclane(group: &str, rank: i64) -> Self {
        Self {
            name: format!("H{}", group),
            homotopy_groups: vec![(0, rank)],
            connective: true,
        }
    }

    pub fn suspension_spectrum(space: &str) -> Self {
        Self {
            name: format!("Σ^∞{}", space),
            homotopy_groups: vec![],
            connective: true,
        }
    }

    pub fn shift(&self, k: i32) -> Self {
        Self {
            name: format!("Σ^{}{}", k, self.name),
            homotopy_groups: self
                .homotopy_groups
                .iter()
                .map(|&(n, r)| (n + k, r))
                .collect(),
            connective: if k > 0 { true } else { self.connective },
        }
    }

    pub fn pi(&self, n: i32) -> i64 {
        self.homotopy_groups
            .iter()
            .find(|&&(d, _)| d == n)
            .map(|&(_, r)| r)
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sphere_spectrum() {
        let s = Spectrum::sphere();
        assert_eq!(s.pi(0), 1);
        assert!(s.connective);
    }

    #[test]
    fn test_eilenberg_maclane() {
        let hz = Spectrum::eilenberg_maclane("ℤ", 1);
        assert_eq!(hz.pi(0), 1);
        assert_eq!(hz.pi(1), 0);
    }

    #[test]
    fn test_shift() {
        let s = Spectrum::sphere();
        let s2 = s.shift(2);
        assert_eq!(s2.pi(2), 1);
        assert_eq!(s2.pi(0), 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__spectrum.rs
