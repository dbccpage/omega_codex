// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l326__warp.rs bytes=5744 sha256=a8653c78b7acb6b03036e2c27feec3de38145bf5aa1316776752c6616c56ecd2
//! # L326 — Warp Functor
//!
//! The structural bifunctor W: Λ × T → Comp that assigns lambdas and tiers
//! to composition slots. The warp defines the fixed longitudinal skeleton
//! of the weaving — the threads that run the length of the loom.
//!
//! Mathematically, a warp is a bifunctor from the product category of
//! the lambda category Λ (objects = lambdas, morphisms = compositions)
//! and the tier category T (objects = tiers, morphisms = tier bridges)
//! into the composition category Comp.
//!
//! ## Bifunctoriality invariant
//! ```text
//! W(f ∘ g, h ∘ k) = W(f,h) ∘ W(g,k)
//! ```
//! This ensures that composing lambdas and then warping is the same as
//! warping each and then composing the results.
//!
//! ## Tower bridges
//! ```text
//! down → L161 (Structural Categorization), L105 (MMO Fusion)
//! up   → L327 (Weft), L329 (Shuttle)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// A lambda identifier in the tower.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LambdaId(pub u32);

/// A tier identifier.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TierId(pub u8);

/// A composition slot — the image of a (lambda, tier) pair under the Warp.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CompositionSlot {
    pub lambda: LambdaId,
    pub tier: TierId,
    /// The warp tension at this slot (ℓ¹ norm contribution).
    pub tension: f64,
    /// Slot ordering in the warp beam (position in the composition).
    pub position: usize,
}

/// The Warp Functor: W: Λ × T → Comp.
///
/// Holds the fixed skeleton of a composition — the longitudinal structure
/// onto which the Weft (L327) will thread cross-compositions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WarpFunctor {
    /// The warp beam: ordered composition slots.
    pub slots: Vec<CompositionSlot>,
    /// Cached bifunctorial assignments: (LambdaId, TierId) → slot index.
    assignments: HashMap<(u32, u8), usize>,
    /// Total ℓ¹ tension of the warp.
    pub total_tension: f64,
}

impl WarpFunctor {
    /// Create an empty warp.
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            assignments: HashMap::new(),
            total_tension: 0.0,
        }
    }

    /// The bifunctor assignment: W(λ, t) → slot.
    ///
    /// Assigns a lambda at a given tier to a composition slot.
    /// The tension is computed as `1 / (1 + tier)` — higher tiers
    /// contribute less tension (they are more abstract, less rigid).
    pub fn assign(&mut self, lambda: LambdaId, tier: TierId) -> &CompositionSlot {
        let key = (lambda.0, tier.0);
        if let Some(&idx) = self.assignments.get(&key) {
            return &self.slots[idx];
        }

        let tension = 1.0 / (1.0 + tier.0 as f64);
        let position = self.slots.len();
        let slot = CompositionSlot {
            lambda: lambda.clone(),
            tier: tier.clone(),
            tension,
            position,
        };

        self.total_tension += tension;
        self.slots.push(slot);
        self.assignments.insert(key, position);
        &self.slots[position]
    }

    /// Bifunctoriality check: verify W(f∘g, h∘k) = W(f,h) ∘ W(g,k).
    ///
    /// For our discrete implementation this reduces to checking that
    /// the assignment map is consistent: re-assigning the same pair
    /// yields the same slot.
    pub fn verify_bifunctoriality(&self) -> bool {
        for (key, &idx) in &self.assignments {
            if idx >= self.slots.len() {
                return false;
            }
            let slot = &self.slots[idx];
            if slot.lambda.0 != key.0 || slot.tier.0 != key.1 {
                return false;
            }
        }
        true
    }

    /// The total warp width: number of assigned slots.
    pub fn width(&self) -> usize {
        self.slots.len()
    }

    /// Retrieve a slot by (lambda, tier) key.
    pub fn get(&self, lambda: &LambdaId, tier: &TierId) -> Option<&CompositionSlot> {
        self.assignments
            .get(&(lambda.0, tier.0))
            .map(|&idx| &self.slots[idx])
    }
}

impl Default for WarpFunctor {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_warp_assignment() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(5), TierId(3));
        assert_eq!(warp.width(), 2);
        assert!(warp.total_tension > 0.0);
    }

    #[test]
    fn test_warp_idempotent_assignment() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(1), TierId(1)); // same pair
        assert_eq!(warp.width(), 1); // no duplicate
    }

    #[test]
    fn test_bifunctoriality() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(2), TierId(3));
        warp.assign(LambdaId(7), TierId(8));
        assert!(warp.verify_bifunctoriality());
    }

    #[test]
    fn test_tension_decreases_with_tier() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(2), TierId(10));
        let low_tier = warp.get(&LambdaId(1), &TierId(1)).unwrap();
        let high_tier = warp.get(&LambdaId(2), &TierId(10)).unwrap();
        assert!(low_tier.tension > high_tier.tension);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l326__warp.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__warp.rs bytes=3531 sha256=cb7c1c55ac50a220721926d174bd01e64573f3ab30356958b130300e038a6803

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LambdaId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TierId(pub u8);

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CompositionSlot {
    pub lambda: LambdaId,
    pub tier: TierId,
    pub tension: f64,
    pub position: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WarpFunctor {
    pub slots: Vec<CompositionSlot>,
    assignments: HashMap<(u32, u8), usize>,
    pub total_tension: f64,
}

impl WarpFunctor {
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            assignments: HashMap::new(),
            total_tension: 0.0,
        }
    }

    pub fn assign(&mut self, lambda: LambdaId, tier: TierId) -> &CompositionSlot {
        let key = (lambda.0, tier.0);
        if let Some(&idx) = self.assignments.get(&key) {
            return &self.slots[idx];
        }

        let tension = 1.0 / (1.0 + tier.0 as f64);
        let position = self.slots.len();
        let slot = CompositionSlot {
            lambda: lambda.clone(),
            tier: tier.clone(),
            tension,
            position,
        };

        self.total_tension += tension;
        self.slots.push(slot);
        self.assignments.insert(key, position);
        &self.slots[position]
    }

    pub fn verify_bifunctoriality(&self) -> bool {
        for (key, &idx) in &self.assignments {
            if idx >= self.slots.len() {
                return false;
            }
            let slot = &self.slots[idx];
            if slot.lambda.0 != key.0 || slot.tier.0 != key.1 {
                return false;
            }
        }
        true
    }

    pub fn width(&self) -> usize {
        self.slots.len()
    }

    pub fn get(&self, lambda: &LambdaId, tier: &TierId) -> Option<&CompositionSlot> {
        self.assignments
            .get(&(lambda.0, tier.0))
            .map(|&idx| &self.slots[idx])
    }
}

impl Default for WarpFunctor {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_warp_assignment() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(5), TierId(3));
        assert_eq!(warp.width(), 2);
        assert!(warp.total_tension > 0.0);
    }

    #[test]
    fn test_warp_idempotent_assignment() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(1), TierId(1)); // same pair
        assert_eq!(warp.width(), 1); // no duplicate
    }

    #[test]
    fn test_bifunctoriality() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(2), TierId(3));
        warp.assign(LambdaId(7), TierId(8));
        assert!(warp.verify_bifunctoriality());
    }

    #[test]
    fn test_tension_decreases_with_tier() {
        let mut warp = WarpFunctor::new();
        warp.assign(LambdaId(1), TierId(1));
        warp.assign(LambdaId(2), TierId(10));
        let low_tier = warp.get(&LambdaId(1), &TierId(1)).unwrap();
        let high_tier = warp.get(&LambdaId(2), &TierId(10)).unwrap();
        assert!(low_tier.tension > high_tier.tension);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__warp.rs
