// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l328__heddle.rs bytes=5256 sha256=b0db60a13d8f4f5bb084ce23c2b276111bec3d11897051945c66c132746f2c1e
//! # L328 — Heddle Lift (Adjoint Lift Operator)
//!
//! The heddle selectively raises threads in a loom. Categorically, this is
//! a left adjoint: `Lift ⊣ Restrict`, where Lift enriches a lambda with
//! compositional metadata needed at a higher tier, and Restrict strips
//! it back to its bare primitive.
//!
//! ## Adjunction
//! ```text
//! Hom_high(Lift(λ), μ) ≅ Hom_low(λ, Restrict(μ))
//! ```
//! Lifting a low-tier lambda to participate in high-tier composition is
//! equivalent to restricting a high-tier composition requirement to accept
//! the low-tier lambda.
//!
//! ## Tower bridges
//! ```text
//! down → L077 (Adjunction), L326 (Warp)
//! up   → L329 (Shuttle), L333 (Jacquard)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::{LambdaId, TierId};
use serde::{Deserialize, Serialize};

/// Compositional metadata attached during lifting.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LiftMetadata {
    /// The original tier of the lambda before lift.
    pub source_tier: TierId,
    /// The target tier after lift.
    pub target_tier: TierId,
    /// Enrichment cost (ℓ¹ penalty for crossing tier boundary).
    pub enrichment_cost: f64,
    /// Whether this lift is reversible (Restrict can recover original).
    pub reversible: bool,
}

/// A lifted lambda: the original plus compositional metadata.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LiftedLambda {
    pub lambda: LambdaId,
    pub metadata: LiftMetadata,
}

/// The Heddle Lift operator: H: Λ_low → Λ_high.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HeddleLift {
    /// Maximum tier gap allowed for a single lift.
    pub max_tier_gap: u8,
    /// The ℓ¹ cost scaling factor per tier crossed.
    pub cost_per_tier: f64,
}

impl HeddleLift {
    pub fn new(max_tier_gap: u8, cost_per_tier: f64) -> Self {
        Self {
            max_tier_gap,
            cost_per_tier,
        }
    }

    /// Lift a lambda from its source tier to a target tier.
    ///
    /// Returns `None` if the tier gap exceeds the maximum,
    /// or if the source tier is already above the target.
    pub fn lift(&self, lambda: LambdaId, source: TierId, target: TierId) -> Option<LiftedLambda> {
        if target.0 <= source.0 {
            return None; // Can't lift downward
        }
        let gap = target.0 - source.0;
        if gap > self.max_tier_gap {
            return None; // Tier gap too large
        }

        let enrichment_cost = self.cost_per_tier * gap as f64;
        Some(LiftedLambda {
            lambda,
            metadata: LiftMetadata {
                source_tier: source,
                target_tier: target,
                enrichment_cost,
                reversible: true,
            },
        })
    }

    /// The right adjoint: Restrict. Strips compositional metadata,
    /// recovering the original lambda at its source tier.
    pub fn restrict(&self, lifted: &LiftedLambda) -> (LambdaId, TierId) {
        (lifted.lambda.clone(), lifted.metadata.source_tier.clone())
    }

    /// Verify the adjunction: Lift ⊣ Restrict.
    ///
    /// For any lifted lambda, restrict(lift(λ)) should recover (λ, source_tier).
    pub fn verify_adjunction(&self, lambda: LambdaId, source: TierId, target: TierId) -> bool {
        if let Some(lifted) = self.lift(lambda.clone(), source.clone(), target) {
            let (recovered_lambda, recovered_tier) = self.restrict(&lifted);
            recovered_lambda == lambda && recovered_tier == source
        } else {
            true // Vacuously true if lift fails
        }
    }
}

impl Default for HeddleLift {
    fn default() -> Self {
        Self::new(10, 0.1) // Allow up to 10-tier gap, 0.1 cost per tier
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_heddle_lift() {
        let heddle = HeddleLift::default();
        let lifted = heddle.lift(LambdaId(5), TierId(1), TierId(8));
        assert!(lifted.is_some());
        let lifted = lifted.unwrap();
        assert_eq!(lifted.lambda, LambdaId(5));
        assert!((lifted.metadata.enrichment_cost - 0.7).abs() < 1e-10);
    }

    #[test]
    fn test_heddle_reject_downward() {
        let heddle = HeddleLift::default();
        assert!(heddle.lift(LambdaId(1), TierId(8), TierId(3)).is_none());
    }

    #[test]
    fn test_heddle_reject_excessive_gap() {
        let heddle = HeddleLift::new(5, 0.1);
        assert!(heddle.lift(LambdaId(1), TierId(1), TierId(15)).is_none());
    }

    #[test]
    fn test_adjunction() {
        let heddle = HeddleLift::default();
        assert!(heddle.verify_adjunction(LambdaId(5), TierId(1), TierId(8)));
        assert!(heddle.verify_adjunction(LambdaId(10), TierId(3), TierId(9)));
    }

    #[test]
    fn test_restrict_recovers_original() {
        let heddle = HeddleLift::default();
        let lifted = heddle.lift(LambdaId(42), TierId(3), TierId(8)).unwrap();
        let (lambda, tier) = heddle.restrict(&lifted);
        assert_eq!(lambda, LambdaId(42));
        assert_eq!(tier, TierId(3));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l328__heddle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__heddle.rs bytes=3535 sha256=b5ef0073d065144d9e7cb6ea69528af77a53612ee9a5457b2e8326ee9f189acc

use crate::ascent::algebra::lambdas::l326::warp::{LambdaId, TierId};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LiftMetadata {
    pub source_tier: TierId,
    pub target_tier: TierId,
    pub enrichment_cost: f64,
    pub reversible: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LiftedLambda {
    pub lambda: LambdaId,
    pub metadata: LiftMetadata,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HeddleLift {
    pub max_tier_gap: u8,
    pub cost_per_tier: f64,
}

impl HeddleLift {
    pub fn new(max_tier_gap: u8, cost_per_tier: f64) -> Self {
        Self {
            max_tier_gap,
            cost_per_tier,
        }
    }

    pub fn lift(&self, lambda: LambdaId, source: TierId, target: TierId) -> Option<LiftedLambda> {
        if target.0 <= source.0 {
            return None; // Can't lift downward
        }
        let gap = target.0 - source.0;
        if gap > self.max_tier_gap {
            return None; // Tier gap too large
        }

        let enrichment_cost = self.cost_per_tier * gap as f64;
        Some(LiftedLambda {
            lambda,
            metadata: LiftMetadata {
                source_tier: source,
                target_tier: target,
                enrichment_cost,
                reversible: true,
            },
        })
    }

    pub fn restrict(&self, lifted: &LiftedLambda) -> (LambdaId, TierId) {
        (lifted.lambda.clone(), lifted.metadata.source_tier.clone())
    }

    pub fn verify_adjunction(&self, lambda: LambdaId, source: TierId, target: TierId) -> bool {
        if let Some(lifted) = self.lift(lambda.clone(), source.clone(), target) {
            let (recovered_lambda, recovered_tier) = self.restrict(&lifted);
            recovered_lambda == lambda && recovered_tier == source
        } else {
            true // Vacuously true if lift fails
        }
    }
}

impl Default for HeddleLift {
    fn default() -> Self {
        Self::new(10, 0.1) // Allow up to 10-tier gap, 0.1 cost per tier
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_heddle_lift() {
        let heddle = HeddleLift::default();
        let lifted = heddle.lift(LambdaId(5), TierId(1), TierId(8));
        assert!(lifted.is_some());
        let lifted = lifted.unwrap();
        assert_eq!(lifted.lambda, LambdaId(5));
        assert!((lifted.metadata.enrichment_cost - 0.7).abs() < 1e-10);
    }

    #[test]
    fn test_heddle_reject_downward() {
        let heddle = HeddleLift::default();
        assert!(heddle.lift(LambdaId(1), TierId(8), TierId(3)).is_none());
    }

    #[test]
    fn test_heddle_reject_excessive_gap() {
        let heddle = HeddleLift::new(5, 0.1);
        assert!(heddle.lift(LambdaId(1), TierId(1), TierId(15)).is_none());
    }

    #[test]
    fn test_adjunction() {
        let heddle = HeddleLift::default();
        assert!(heddle.verify_adjunction(LambdaId(5), TierId(1), TierId(8)));
        assert!(heddle.verify_adjunction(LambdaId(10), TierId(3), TierId(9)));
    }

    #[test]
    fn test_restrict_recovers_original() {
        let heddle = HeddleLift::default();
        let lifted = heddle.lift(LambdaId(42), TierId(3), TierId(8)).unwrap();
        let (lambda, tier) = heddle.restrict(&lifted);
        assert_eq!(lambda, LambdaId(42));
        assert_eq!(tier, TierId(3));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__heddle.rs
