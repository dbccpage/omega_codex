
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
