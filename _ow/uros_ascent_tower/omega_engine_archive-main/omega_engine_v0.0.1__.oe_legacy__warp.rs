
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
