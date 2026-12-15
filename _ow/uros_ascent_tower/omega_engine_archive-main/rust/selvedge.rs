// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l332__selvedge.rs bytes=6352 sha256=e4daa857efd075470c45f61775633bf01ae497a47d653677a6cde566e5008d50
//! # L332 — Selvedge Boundary (Idempotent Boundary Monad)
//!
//! The selvedge is the finished edge of a fabric that prevents unraveling.
//! Categorically, it is an idempotent monad S: ∂Comp → ∂Comp on the
//! boundary of the composition space.
//!
//! ## Monad laws
//! ```text
//! η: Id → S       (unit: every boundary point gets stabilized)
//! μ: S² → S       (multiplication: stabilizing twice = stabilizing once)
//! S² = S           (idempotency: the selvedge is a closure operation)
//! ```
//!
//! The selvedge prevents H¹ tears at composition boundaries by ensuring
//! that edge lambdas are firmly attached to their neighbors.
//!
//! ## Tower bridges
//! ```text
//! down → L076 (Monad), L330 (Tension)
//! up   → L334 (Invariant), L335 (Cloth)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

/// A boundary element: a lambda at the edge of a composition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BoundaryElement {
    pub lambda: LambdaId,
    /// The boundary type: left edge, right edge, or interior junction.
    pub boundary_type: BoundaryType,
    /// Whether this element has been stabilized by the selvedge.
    pub stabilized: bool,
    /// The binding strength to neighbors (higher = more stable).
    pub binding_strength: f64,
}

/// The type of boundary position.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum BoundaryType {
    /// Left edge of composition (first lambda).
    LeftEdge,
    /// Right edge of composition (last lambda).
    RightEdge,
    /// Interior junction between two sub-compositions.
    Junction,
}

/// The Selvedge Boundary monad: S: ∂Comp → ∂Comp.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SelvedgeBoundary {
    /// Minimum binding strength for stability.
    pub stability_threshold: f64,
    /// The reinforcement increment applied during stabilization.
    pub reinforcement: f64,
}

impl SelvedgeBoundary {
    pub fn new(stability_threshold: f64, reinforcement: f64) -> Self {
        Self {
            stability_threshold,
            reinforcement,
        }
    }

    /// The unit η: Id → S. Wraps a lambda as a boundary element.
    pub fn unit(&self, lambda: LambdaId, boundary_type: BoundaryType) -> BoundaryElement {
        BoundaryElement {
            lambda,
            boundary_type,
            stabilized: false,
            binding_strength: 0.0,
        }
    }

    /// Apply the selvedge: stabilize a boundary element.
    ///
    /// If already stabilized, this is a no-op (idempotency: S² = S).
    pub fn apply(&self, element: &mut BoundaryElement) {
        if element.stabilized {
            return; // S² = S: already stabilized
        }

        element.binding_strength += self.reinforcement;
        if element.binding_strength >= self.stability_threshold {
            element.stabilized = true;
        }
    }

    /// The multiplication μ: S² → S. Verify idempotency.
    ///
    /// The monad law S² = S means that once an element is fully stabilized,
    /// applying the selvedge again produces no change.
    pub fn verify_idempotency(&self, lambda: LambdaId) -> bool {
        let mut e1 = self.unit(lambda.clone(), BoundaryType::LeftEdge);
        // Fully stabilize first (reach the closure)
        for _ in 0..((self.stability_threshold / self.reinforcement).ceil() as usize + 1) {
            self.apply(&mut e1);
            if e1.stabilized {
                break;
            }
        }
        let state_after_closure = e1.clone();

        // Now apply again — should be a no-op (S² = S)
        self.apply(&mut e1);
        e1 == state_after_closure
    }

    /// Stabilize an entire composition boundary.
    ///
    /// Returns the number of elements that needed stabilization.
    pub fn stabilize_boundary(&self, elements: &mut [BoundaryElement]) -> usize {
        let mut count = 0;
        for elem in elements.iter_mut() {
            if !elem.stabilized {
                // Apply repeatedly until stable or reinforcement accumulates
                for _ in 0..((self.stability_threshold / self.reinforcement).ceil() as usize) {
                    self.apply(elem);
                    if elem.stabilized {
                        break;
                    }
                }
                if elem.stabilized {
                    count += 1;
                }
            }
        }
        count
    }

    /// Check if the entire boundary is stable (no fraying edges).
    pub fn is_boundary_stable(&self, elements: &[BoundaryElement]) -> bool {
        elements.iter().all(|e| e.stabilized)
    }
}

impl Default for SelvedgeBoundary {
    fn default() -> Self {
        Self::new(1.0, 0.5)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_selvedge_idempotency() {
        let selvedge = SelvedgeBoundary::default();
        assert!(selvedge.verify_idempotency(LambdaId(5)));
    }

    #[test]
    fn test_selvedge_stabilization() {
        let selvedge = SelvedgeBoundary::default();
        let mut boundary = vec![
            selvedge.unit(LambdaId(1), BoundaryType::LeftEdge),
            selvedge.unit(LambdaId(5), BoundaryType::Junction),
            selvedge.unit(LambdaId(10), BoundaryType::RightEdge),
        ];

        let stabilized = selvedge.stabilize_boundary(&mut boundary);
        assert_eq!(stabilized, 3);
        assert!(selvedge.is_boundary_stable(&boundary));
    }

    #[test]
    fn test_unit_creates_unstable() {
        let selvedge = SelvedgeBoundary::default();
        let elem = selvedge.unit(LambdaId(1), BoundaryType::LeftEdge);
        assert!(!elem.stabilized);
        assert_eq!(elem.binding_strength, 0.0);
    }

    #[test]
    fn test_double_application_idempotent() {
        let selvedge = SelvedgeBoundary::new(0.5, 1.0);
        let mut elem = selvedge.unit(LambdaId(1), BoundaryType::LeftEdge);
        selvedge.apply(&mut elem);
        assert!(elem.stabilized);
        let snap = elem.clone();
        selvedge.apply(&mut elem);
        assert_eq!(elem, snap); // Idempotent
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l332__selvedge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__selvedge.rs bytes=4099 sha256=de3058fd6e983c970c36738239625b99dd063c4971b6f0f0ddddd98e07689893

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BoundaryElement {
    pub lambda: LambdaId,
    pub boundary_type: BoundaryType,
    pub stabilized: bool,
    pub binding_strength: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum BoundaryType {
    LeftEdge,
    RightEdge,
    Junction,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SelvedgeBoundary {
    pub stability_threshold: f64,
    pub reinforcement: f64,
}

impl SelvedgeBoundary {
    pub fn new(stability_threshold: f64, reinforcement: f64) -> Self {
        Self {
            stability_threshold,
            reinforcement,
        }
    }

    pub fn unit(&self, lambda: LambdaId, boundary_type: BoundaryType) -> BoundaryElement {
        BoundaryElement {
            lambda,
            boundary_type,
            stabilized: false,
            binding_strength: 0.0,
        }
    }

    pub fn apply(&self, element: &mut BoundaryElement) {
        if element.stabilized {
            return; // S² = S: already stabilized
        }

        element.binding_strength += self.reinforcement;
        if element.binding_strength >= self.stability_threshold {
            element.stabilized = true;
        }
    }

    pub fn verify_idempotency(&self, lambda: LambdaId) -> bool {
        let mut e1 = self.unit(lambda.clone(), BoundaryType::LeftEdge);
        for _ in 0..((self.stability_threshold / self.reinforcement).ceil() as usize + 1) {
            self.apply(&mut e1);
            if e1.stabilized {
                break;
            }
        }
        let state_after_closure = e1.clone();

        self.apply(&mut e1);
        e1 == state_after_closure
    }

    pub fn stabilize_boundary(&self, elements: &mut [BoundaryElement]) -> usize {
        let mut count = 0;
        for elem in elements.iter_mut() {
            if !elem.stabilized {
                for _ in 0..((self.stability_threshold / self.reinforcement).ceil() as usize) {
                    self.apply(elem);
                    if elem.stabilized {
                        break;
                    }
                }
                if elem.stabilized {
                    count += 1;
                }
            }
        }
        count
    }

    pub fn is_boundary_stable(&self, elements: &[BoundaryElement]) -> bool {
        elements.iter().all(|e| e.stabilized)
    }
}

impl Default for SelvedgeBoundary {
    fn default() -> Self {
        Self::new(1.0, 0.5)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_selvedge_idempotency() {
        let selvedge = SelvedgeBoundary::default();
        assert!(selvedge.verify_idempotency(LambdaId(5)));
    }

    #[test]
    fn test_selvedge_stabilization() {
        let selvedge = SelvedgeBoundary::default();
        let mut boundary = vec![
            selvedge.unit(LambdaId(1), BoundaryType::LeftEdge),
            selvedge.unit(LambdaId(5), BoundaryType::Junction),
            selvedge.unit(LambdaId(10), BoundaryType::RightEdge),
        ];

        let stabilized = selvedge.stabilize_boundary(&mut boundary);
        assert_eq!(stabilized, 3);
        assert!(selvedge.is_boundary_stable(&boundary));
    }

    #[test]
    fn test_unit_creates_unstable() {
        let selvedge = SelvedgeBoundary::default();
        let elem = selvedge.unit(LambdaId(1), BoundaryType::LeftEdge);
        assert!(!elem.stabilized);
        assert_eq!(elem.binding_strength, 0.0);
    }

    #[test]
    fn test_double_application_idempotent() {
        let selvedge = SelvedgeBoundary::new(0.5, 1.0);
        let mut elem = selvedge.unit(LambdaId(1), BoundaryType::LeftEdge);
        selvedge.apply(&mut elem);
        assert!(elem.stabilized);
        let snap = elem.clone();
        selvedge.apply(&mut elem);
        assert_eq!(elem, snap); // Idempotent
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__selvedge.rs
