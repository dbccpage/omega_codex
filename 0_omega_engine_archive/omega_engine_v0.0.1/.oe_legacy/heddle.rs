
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
