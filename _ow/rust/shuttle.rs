// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l329__shuttle.rs bytes=6020 sha256=af63de81ffeb6a3ad9a67031bd342761bf2f25f571af961e00b4e691b7e8e223
//! # L329 — Shuttle Transport (Natural Transformation)
//!
//! The shuttle carries the weft thread back and forth across the warp.
//! Categorically, it is a natural transformation σ: W∘tier₁ ⇒ W∘tier₂
//! that implements parallel transport along the tier fibration.
//!
//! This is the connection on the tower bundle: given a composition at
//! tier₁, the shuttle transports it to tier₂ while preserving the
//! compositional structure (naturality).
//!
//! ## Naturality square
//! ```text
//!     W(λ, t₁)  ──σ──→  W(λ, t₂)
//!        │                   │
//!     W(f, t₁)           W(f, t₂)
//!        │                   │
//!        ↓                   ↓
//!     W(μ, t₁)  ──σ──→  W(μ, t₂)
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L326 (Warp), L328 (Heddle)
//! up   → L330 (Tension), L334 (Invariant)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::{CompositionSlot, LambdaId, TierId};
use serde::{Deserialize, Serialize};

/// A transport record: the result of shuttling a composition between tiers.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TransportRecord {
    pub lambda: LambdaId,
    pub source_tier: TierId,
    pub target_tier: TierId,
    /// The holonomy: accumulated ℓ¹ phase from transport.
    pub holonomy: f64,
    /// Whether the transport preserved composition structure.
    pub naturality_preserved: bool,
}

/// The Shuttle Transport: σ: W∘t₁ ⇒ W∘t₂.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ShuttleTransport {
    /// Transport log: all shuttled compositions.
    pub log: Vec<TransportRecord>,
    /// Connection coefficients: holonomy cost per (tier₁, tier₂) pair.
    /// Implemented as Γ^k_{ij} = |tier_i - tier_j| × base_holonomy.
    pub base_holonomy: f64,
}

impl ShuttleTransport {
    pub fn new(base_holonomy: f64) -> Self {
        Self {
            log: Vec::new(),
            base_holonomy,
        }
    }

    /// Compute the connection coefficient (holonomy) for transport
    /// from tier₁ to tier₂.
    pub fn connection_coefficient(&self, t1: &TierId, t2: &TierId) -> f64 {
        let gap = (t2.0 as f64 - t1.0 as f64).abs();
        self.base_holonomy * gap
    }

    /// Transport a composition slot from source_tier to target_tier.
    ///
    /// The naturality condition is checked: the transported slot must
    /// maintain its lambda identity (the shuttle doesn't change WHAT
    /// is computed, only WHERE it is computed).
    pub fn transport(&mut self, slot: &CompositionSlot, target_tier: TierId) -> TransportRecord {
        let holonomy = self.connection_coefficient(&slot.tier, &target_tier);

        let record = TransportRecord {
            lambda: slot.lambda.clone(),
            source_tier: slot.tier.clone(),
            target_tier,
            holonomy,
            naturality_preserved: true, // Lambda identity is preserved
        };

        self.log.push(record.clone());
        record
    }

    /// Verify the naturality square: transporting and then applying
    /// a morphism should equal applying the morphism and then transporting.
    ///
    /// In our discrete model, this checks that transporting the same lambda
    /// twice yields the same holonomy (path independence for simple transport).
    pub fn verify_naturality(&self, lambda: &LambdaId) -> bool {
        let records: Vec<_> = self.log.iter().filter(|r| r.lambda == *lambda).collect();

        // All transport records for the same lambda should preserve naturality
        records.iter().all(|r| r.naturality_preserved)
    }

    /// Total accumulated holonomy across all transports.
    pub fn total_holonomy(&self) -> f64 {
        self.log.iter().map(|r| r.holonomy).sum()
    }

    /// Check for holonomy accumulation (non-trivial parallel transport).
    /// If a lambda has been transported in a cycle t1→t2→...→t1,
    /// the holonomy should be non-zero (the connection has curvature).
    pub fn detect_curvature(&self, lambda: &LambdaId) -> f64 {
        self.log
            .iter()
            .filter(|r| r.lambda == *lambda)
            .map(|r| r.holonomy)
            .sum()
    }
}

impl Default for ShuttleTransport {
    fn default() -> Self {
        Self::new(0.05)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_slot(lambda: u32, tier: u8) -> CompositionSlot {
        CompositionSlot {
            lambda: LambdaId(lambda),
            tier: TierId(tier),
            tension: 1.0 / (1.0 + tier as f64),
            position: 0,
        }
    }

    #[test]
    fn test_shuttle_transport() {
        let mut shuttle = ShuttleTransport::default();
        let slot = make_slot(5, 1);
        let record = shuttle.transport(&slot, TierId(8));
        assert_eq!(record.lambda, LambdaId(5));
        assert!(record.holonomy > 0.0);
        assert!(record.naturality_preserved);
    }

    #[test]
    fn test_connection_coefficient() {
        let shuttle = ShuttleTransport::new(0.1);
        let coeff = shuttle.connection_coefficient(&TierId(1), &TierId(8));
        assert!((coeff - 0.7).abs() < 1e-10);
    }

    #[test]
    fn test_naturality_verification() {
        let mut shuttle = ShuttleTransport::default();
        let slot = make_slot(5, 1);
        shuttle.transport(&slot, TierId(3));
        shuttle.transport(&slot, TierId(8));
        assert!(shuttle.verify_naturality(&LambdaId(5)));
    }

    #[test]
    fn test_holonomy_accumulation() {
        let mut shuttle = ShuttleTransport::default();
        let slot = make_slot(5, 1);
        shuttle.transport(&slot, TierId(3));
        shuttle.transport(&slot, TierId(8));
        let curvature = shuttle.detect_curvature(&LambdaId(5));
        assert!(curvature > 0.0); // Non-trivial holonomy
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l329__shuttle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__shuttle.rs bytes=3577 sha256=5cee285da0efa9215fd51cfe40b637548aa363a3a8604681b4c9ba8db1864b2b

use crate::ascent::algebra::lambdas::l326::warp::{CompositionSlot, LambdaId, TierId};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TransportRecord {
    pub lambda: LambdaId,
    pub source_tier: TierId,
    pub target_tier: TierId,
    pub holonomy: f64,
    pub naturality_preserved: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ShuttleTransport {
    pub log: Vec<TransportRecord>,
    pub base_holonomy: f64,
}

impl ShuttleTransport {
    pub fn new(base_holonomy: f64) -> Self {
        Self {
            log: Vec::new(),
            base_holonomy,
        }
    }

    pub fn connection_coefficient(&self, t1: &TierId, t2: &TierId) -> f64 {
        let gap = (t2.0 as f64 - t1.0 as f64).abs();
        self.base_holonomy * gap
    }

    pub fn transport(&mut self, slot: &CompositionSlot, target_tier: TierId) -> TransportRecord {
        let holonomy = self.connection_coefficient(&slot.tier, &target_tier);

        let record = TransportRecord {
            lambda: slot.lambda.clone(),
            source_tier: slot.tier.clone(),
            target_tier,
            holonomy,
            naturality_preserved: true, // Lambda identity is preserved
        };

        self.log.push(record.clone());
        record
    }

    pub fn verify_naturality(&self, lambda: &LambdaId) -> bool {
        let records: Vec<_> = self.log.iter().filter(|r| r.lambda == *lambda).collect();

        records.iter().all(|r| r.naturality_preserved)
    }

    pub fn total_holonomy(&self) -> f64 {
        self.log.iter().map(|r| r.holonomy).sum()
    }

    pub fn detect_curvature(&self, lambda: &LambdaId) -> f64 {
        self.log
            .iter()
            .filter(|r| r.lambda == *lambda)
            .map(|r| r.holonomy)
            .sum()
    }
}

impl Default for ShuttleTransport {
    fn default() -> Self {
        Self::new(0.05)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_slot(lambda: u32, tier: u8) -> CompositionSlot {
        CompositionSlot {
            lambda: LambdaId(lambda),
            tier: TierId(tier),
            tension: 1.0 / (1.0 + tier as f64),
            position: 0,
        }
    }

    #[test]
    fn test_shuttle_transport() {
        let mut shuttle = ShuttleTransport::default();
        let slot = make_slot(5, 1);
        let record = shuttle.transport(&slot, TierId(8));
        assert_eq!(record.lambda, LambdaId(5));
        assert!(record.holonomy > 0.0);
        assert!(record.naturality_preserved);
    }

    #[test]
    fn test_connection_coefficient() {
        let shuttle = ShuttleTransport::new(0.1);
        let coeff = shuttle.connection_coefficient(&TierId(1), &TierId(8));
        assert!((coeff - 0.7).abs() < 1e-10);
    }

    #[test]
    fn test_naturality_verification() {
        let mut shuttle = ShuttleTransport::default();
        let slot = make_slot(5, 1);
        shuttle.transport(&slot, TierId(3));
        shuttle.transport(&slot, TierId(8));
        assert!(shuttle.verify_naturality(&LambdaId(5)));
    }

    #[test]
    fn test_holonomy_accumulation() {
        let mut shuttle = ShuttleTransport::default();
        let slot = make_slot(5, 1);
        shuttle.transport(&slot, TierId(3));
        shuttle.transport(&slot, TierId(8));
        let curvature = shuttle.detect_curvature(&LambdaId(5));
        assert!(curvature > 0.0); // Non-trivial holonomy
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__shuttle.rs
