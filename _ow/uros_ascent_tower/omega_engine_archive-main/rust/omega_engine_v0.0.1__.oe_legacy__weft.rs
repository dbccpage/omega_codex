
use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct WeftMorphism {
    pub source: LambdaId,
    pub target: LambdaId,
    pub composition_type: CompositionType,
    pub l1_cost: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CompositionType {
    Direct,
    Monoidal,
    NaturalTransform,
    Adjoint,
    Profunctorial { intermediary: LambdaId },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WeftFunctor {
    pub morphisms: Vec<WeftMorphism>,
}

impl WeftFunctor {
    pub fn new() -> Self {
        Self {
            morphisms: Vec::new(),
        }
    }

    pub fn thread(
        &mut self,
        source: LambdaId,
        target: LambdaId,
        comp_type: CompositionType,
        l1_cost: f64,
    ) {
        self.morphisms.push(WeftMorphism {
            source,
            target,
            composition_type: comp_type,
            l1_cost,
        });
    }

    pub fn compose_via_coend(
        &self,
        a: &LambdaId,
        c: &LambdaId,
    ) -> Option<(WeftMorphism, WeftMorphism)> {
        let mut best: Option<(WeftMorphism, WeftMorphism, f64)> = None;

        for m1 in &self.morphisms {
            if m1.source != *a {
                continue;
            }
            for m2 in &self.morphisms {
                if m2.target != *c {
                    continue;
                }
                if m1.target != m2.source {
                    continue;
                }
                let total_cost = m1.l1_cost + m2.l1_cost;
                if best.as_ref().map_or(true, |b| total_cost < b.2) {
                    best = Some((m1.clone(), m2.clone(), total_cost));
                }
            }
        }

        best.map(|(m1, m2, _)| (m1, m2))
    }

    pub fn total_l1_cost(&self) -> f64 {
        self.morphisms.iter().map(|m| m.l1_cost).sum()
    }

    pub fn crossing_count(&self) -> usize {
        self.morphisms.len()
    }
}

impl Default for WeftFunctor {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_weft_thread() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(5), CompositionType::Direct, 0.3);
        assert_eq!(weft.crossing_count(), 1);
    }

    #[test]
    fn test_coend_composition() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(5), CompositionType::Direct, 0.2);
        weft.thread(LambdaId(5), LambdaId(10), CompositionType::Monoidal, 0.3);
        weft.thread(LambdaId(1), LambdaId(7), CompositionType::Direct, 0.5);
        weft.thread(LambdaId(7), LambdaId(10), CompositionType::Direct, 0.6);

        let result = weft.compose_via_coend(&LambdaId(1), &LambdaId(10));
        assert!(result.is_some());
        let (m1, m2) = result.unwrap();
        assert_eq!(m1.target, LambdaId(5));
        assert_eq!(m2.source, LambdaId(5));
    }

    #[test]
    fn test_total_l1_cost() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(2), CompositionType::Direct, 0.5);
        weft.thread(LambdaId(2), LambdaId(3), CompositionType::Adjoint, 0.7);
        assert!((weft.total_l1_cost() - 1.2).abs() < 1e-10);
    }
}
