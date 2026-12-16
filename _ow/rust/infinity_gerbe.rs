// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l190__infinity_gerbe.rs bytes=1767 sha256=7d9dffcc7da1b7dc68456079a5f0556c132dacc160a0cd1430e91eb818572032
//! # L190 — ∞-Gerbes
//!
//! An ∞-gerbe is a connected, non-empty ∞-groupoid fibered over a space.
//! Gerbes are classified by H²(X; A) for a band A, generalizing
//! line bundles (H¹) to higher categorical structures.
//!
//! ## Tower bridges
//! ```text
//! down → L186 (∞-topoi), L188 (∞-sheaves)
//! up   → L195 (K-theory: gerbes appear in twisted K-theory)
//! ```

use serde::{Deserialize, Serialize};

/// An ∞-gerbe with band A.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InfinityGerbe {
    pub name: String,
    /// The band (coefficient group): e.g., "Z", "Z/2", "U(1)".
    pub band: String,
    /// Degree: n-gerbe is classified by H^{n+1}(X; A).
    pub degree: usize,
    /// Dixmier-Douady class (for 1-gerbes with band U(1)).
    pub dd_class: Option<i64>,
}

impl InfinityGerbe {
    /// A U(1)-gerbe (=bundle gerbe) classified by H³(X; ℤ).
    pub fn bundle_gerbe(dd_class: i64) -> Self {
        Self {
            name: format!("BG(dd={})", dd_class),
            band: "U(1)".to_string(),
            degree: 1,
            dd_class: Some(dd_class),
        }
    }

    /// An n-gerbe with abelian band A.
    pub fn n_gerbe(n: usize, band: &str) -> Self {
        Self {
            name: format!("{}-Gerbe({})", n, band),
            band: band.to_string(),
            degree: n,
            dd_class: None,
        }
    }

    /// The classifying cohomology degree.
    pub fn classifying_degree(&self) -> usize {
        self.degree + 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bundle_gerbe() {
        let g = InfinityGerbe::bundle_gerbe(1);
        assert_eq!(g.classifying_degree(), 2);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l190__infinity_gerbe.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__infinity_gerbe.rs bytes=1002 sha256=8fd83ecb48f1cd5d58ced2fd6318b46d326f8cb2796fd646e91a3c3e0f414b37

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InfinityGerbe {
    pub name: String,
    pub band: String,
    pub degree: usize,
    pub dd_class: Option<i64>,
}

impl InfinityGerbe {
    pub fn bundle_gerbe(dd_class: i64) -> Self {
        Self {
            name: format!("BG(dd={})", dd_class),
            band: "U(1)".to_string(),
            degree: 1,
            dd_class: Some(dd_class),
        }
    }

    pub fn n_gerbe(n: usize, band: &str) -> Self {
        Self {
            name: format!("{}-Gerbe({})", n, band),
            band: band.to_string(),
            degree: n,
            dd_class: None,
        }
    }

    pub fn classifying_degree(&self) -> usize {
        self.degree + 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bundle_gerbe() {
        let g = InfinityGerbe::bundle_gerbe(1);
        assert_eq!(g.classifying_degree(), 2);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__infinity_gerbe.rs
