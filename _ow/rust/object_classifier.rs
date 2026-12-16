// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l189__object_classifier.rs bytes=1865 sha256=aa41bea28db4e2c6dced9a4b7c7bbb75afffc8952267b4813a39fa1b5c4935eb
//! # L189 — Object Classifier
//!
//! The object classifier in an ∞-topos X is an object U such that
//! maps X → U classify objects of X_{/X} (fibrations over X).
//! This is the ∞-categorical analogue of the subobject classifier in a 1-topos.
//!
//! ## Tower bridges
//! ```text
//! down → L186 (∞-topoi: object classifier is a defining feature)
//! up   → L200 (univalence: the universe is an object classifier)
//! ```

use serde::{Deserialize, Serialize};

/// The object classifier universe.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObjectClassifier {
    pub name: String,
    /// Universe level (for stratified universes).
    pub level: usize,
    /// Whether this universe is univalent.
    pub univalent: bool,
}

/// A classified fibration: a map classified by a map into the universe.
#[derive(Debug, Clone)]
pub struct ClassifiedFibration {
    pub base_name: String,
    pub fiber_dim: usize,
    pub classifying_map: String,
}

impl ObjectClassifier {
    /// The universe U_n at level n.
    pub fn universe(n: usize) -> Self {
        Self {
            name: format!("U_{}", n),
            level: n,
            univalent: true,
        }
    }

    /// Classify a fibration: given a map f: E → B, produce the
    /// classifying map φ: B → U such that E ≃ φ*(U~).
    pub fn classify(&self, base: &str, fiber_dim: usize) -> ClassifiedFibration {
        ClassifiedFibration {
            base_name: base.to_string(),
            fiber_dim,
            classifying_map: format!("φ: {} → {}", base, self.name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_universe_creation() {
        let u = ObjectClassifier::universe(0);
        assert!(u.univalent);
        assert_eq!(u.level, 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l189__object_classifier.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__object_classifier.rs bytes=1040 sha256=1b3be4ba1721c203ac367c2c8a3f925a2c2d76427a5f4da75cea0528e7030608

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObjectClassifier {
    pub name: String,
    pub level: usize,
    pub univalent: bool,
}

#[derive(Debug, Clone)]
pub struct ClassifiedFibration {
    pub base_name: String,
    pub fiber_dim: usize,
    pub classifying_map: String,
}

impl ObjectClassifier {
    pub fn universe(n: usize) -> Self {
        Self {
            name: format!("U_{}", n),
            level: n,
            univalent: true,
        }
    }

    pub fn classify(&self, base: &str, fiber_dim: usize) -> ClassifiedFibration {
        ClassifiedFibration {
            base_name: base.to_string(),
            fiber_dim,
            classifying_map: format!("φ: {} → {}", base, self.name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_universe_creation() {
        let u = ObjectClassifier::universe(0);
        assert!(u.univalent);
        assert_eq!(u.level, 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__object_classifier.rs
