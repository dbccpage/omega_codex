
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HolonomyElement {
    pub phase: f64,
}

impl HolonomyElement {
    pub fn trivial() -> Self {
        Self { phase: 0.0 }
    }

    pub fn from_phase(theta: f64) -> Self {
        Self { phase: theta }
    }

    pub fn as_unit_complex(&self) -> (f64, f64) {
        (self.phase.cos(), self.phase.sin())
    }

    pub fn is_trivial(&self, threshold: f64) -> bool {
        2.0 * (self.phase / 2.0).sin().abs() < threshold
    }

    pub fn compose(&self, other: &Self) -> Self {
        Self {
            phase: self.phase + other.phase,
        }
    }

    pub fn inverse(&self) -> Self {
        Self { phase: -self.phase }
    }

    pub fn l1_obstruction(&self) -> f64 {
        2.0 * (self.phase / 2.0).sin().abs()
    }
}

pub fn loop_closes(
    rho_start: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
    rho_end: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
    threshold: f64,
) -> bool {
    use crate::ascent::lambdas::l097::sbe::metrics::trace_distance;
    trace_distance(rho_start, rho_end) < threshold
}

pub fn holonomy_from_curvatures(curvatures: &[f64]) -> HolonomyElement {
    let theta: f64 = curvatures.iter().sum();
    HolonomyElement::from_phase(theta)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_holonomy_is_identity() {
        let h = HolonomyElement::trivial();
        assert!(h.is_trivial(1e-10));
        let (re, im) = h.as_unit_complex();
        assert!((re - 1.0).abs() < 1e-10);
        assert!(im.abs() < 1e-10);
    }

    #[test]
    fn test_full_rotation_is_trivial() {
        use std::f64::consts::TAU;
        let h = HolonomyElement::from_phase(TAU);
        assert!(h.is_trivial(1e-10), "2π rotation must be trivial holonomy");
    }

    #[test]
    fn test_half_rotation_is_not_trivial() {
        use std::f64::consts::PI;
        let h = HolonomyElement::from_phase(PI);
        assert!(
            !h.is_trivial(1e-3),
            "π rotation must be non-trivial holonomy"
        );
        assert!((h.l1_obstruction() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_compose_holonomies() {
        use std::f64::consts::PI;
        let quarter = HolonomyElement::from_phase(PI / 2.0);
        let half = quarter.compose(&quarter);
        assert!((half.phase - PI).abs() < 1e-10);
    }

    #[test]
    fn test_inverse_holonomy() {
        use std::f64::consts::PI;
        let h = HolonomyElement::from_phase(PI / 3.0);
        let composed = h.compose(&h.inverse());
        assert!(composed.is_trivial(1e-10), "h · h⁻¹ must be trivial");
    }
}
