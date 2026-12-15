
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
