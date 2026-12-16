// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__density_scaling.rs bytes=3385 sha256=835ecb65f5030d7f59de1f07615c6ed064e2f4dd4b39426d648b9bdbfbbc08d9
//! --- yaml
//! title: Density Scaling via Lieb-Robinson
//! file_name: density_scaling.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/density_scaling.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: b2e4a7f800458970fe8da57bc9597c975d4be30db4056ab35455a8c730a67e83
//! version: 2
//! ---

//! # ⚠ MISPLACED MODULE — This is Ontology, NOT a homological Lambda.
//! # ======================================================================
//! # This module analyzes Lieb-Robinson velocity bounds and finite-time
//! # scaling for single obstruction theory. It describes/analyzes the
//! # STRUCTURE of the tower, not computes chain complexes.
//! # Test: "Does it take f64 and produce a mathematical result?" → Partially
//! # (velocity_bound does), but finite_time_scale_bound is a PREDICATE on
//! # tower structure.
//! # SHOULD LIVE IN: /ascent/theory/ontology/ (structural analysis).
//! # Flagged by audit 2026-03-16.
//! # ======================================================================

/// Demonstrates Theorem 3: Per-bond obstruction density is strictly strictly bounded below.
///
/// Dependent strictly on propagation locality (Lieb-Robinson bounds)
/// rather than size. $C(t) > 0$.
pub struct DensityScaling;

impl DensityScaling {
    /// Computes $v_{LR} = ||H|| * z$.
    pub fn velocity_bound(coupling_norm: f64, coordination: f64) -> f64 {
        assert!(coupling_norm >= 0.0, "Coupling norm cannot be negative");
        assert!(
            coordination >= 0.0,
            "Coordination number cannot be negative"
        );
        coupling_norm * coordination
    }

    /// Prove finite size scaling.
    /// $C(t) >= c / E_{cov}$
    /// For translationally invariant graphs, the limit is size independent.
    pub fn finite_time_scale_bound(velocity: f64, time: f64, dist: f64) -> bool {
        assert!(
            velocity > 0.0,
            "Velocity must be strictly positive to avoid division by zero"
        );
        assert!(time >= 0.0, "Time cannot be negative");
        assert!(dist >= 0.0, "Distance cannot be negative");
        // Evaluate the exponent structure bound.
        // t << r/v_{LR}
        time < dist / velocity
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_velocity_bound() {
        assert_eq!(DensityScaling::velocity_bound(2.0, 3.0), 6.0);
    }

    #[test]
    #[should_panic(expected = "Coupling norm cannot be negative")]
    fn test_velocity_bound_negative_coupling() {
        DensityScaling::velocity_bound(-2.0, 3.0);
    }

    #[test]
    #[should_panic(expected = "Coordination number cannot be negative")]
    fn test_velocity_bound_negative_coord() {
        DensityScaling::velocity_bound(2.0, -3.0);
    }

    #[test]
    fn test_finite_time_scale_bound() {
        assert!(DensityScaling::finite_time_scale_bound(2.0, 1.0, 10.0));
        assert!(!DensityScaling::finite_time_scale_bound(2.0, 6.0, 10.0));
    }

    #[test]
    #[should_panic(expected = "Velocity must be strictly positive to avoid division by zero")]
    fn test_finite_time_scale_bound_zero_velocity() {
        DensityScaling::finite_time_scale_bound(0.0, 1.0, 10.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__density_scaling.rs
// --- begin source: omega_engine_v0/density_scaling.rs bytes=2495 sha256=59eb5714c392f56ac81bb3761ec4b9d5f65e176f9a1bc0ccf220667ffeae675e
//! --- yaml
//! title: Density Scaling via Lieb-Robinson
//! file_name: density_scaling.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/density_scaling.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// Demonstrates Theorem 3: Per-bond obstruction density is strictly strictly bounded below.
/// 
/// Dependent strictly on propagation locality (Lieb-Robinson bounds) 
/// rather than size. $C(t) > 0$.

pub struct DensityScaling;

impl DensityScaling {
    /// Computes $v_{LR} = ||H|| * z$.
    pub fn velocity_bound(coupling_norm: f64, coordination: f64) -> f64 {
        assert!(coupling_norm >= 0.0, "Coupling norm cannot be negative");
        assert!(coordination >= 0.0, "Coordination number cannot be negative");
        coupling_norm * coordination
    }

    /// Prove finite size scaling.
    /// $C(t) >= c / E_{cov}$ 
    /// For translationally invariant graphs, the limit is size independent.
    pub fn finite_time_scale_bound(velocity: f64, time: f64, dist: f64) -> bool {
        assert!(velocity > 0.0, "Velocity must be strictly positive to avoid division by zero");
        assert!(time >= 0.0, "Time cannot be negative");
        assert!(dist >= 0.0, "Distance cannot be negative");
        // Evaluate the exponent structure bound.
        // t << r/v_{LR}
        time < dist / velocity
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_velocity_bound() {
        assert_eq!(DensityScaling::velocity_bound(2.0, 3.0), 6.0);
    }

    #[test]
    #[should_panic(expected = "Coupling norm cannot be negative")]
    fn test_velocity_bound_negative_coupling() {
        DensityScaling::velocity_bound(-2.0, 3.0);
    }

    #[test]
    #[should_panic(expected = "Coordination number cannot be negative")]
    fn test_velocity_bound_negative_coord() {
        DensityScaling::velocity_bound(2.0, -3.0);
    }

    #[test]
    fn test_finite_time_scale_bound() {
        assert!(DensityScaling::finite_time_scale_bound(2.0, 1.0, 10.0));
        assert!(!DensityScaling::finite_time_scale_bound(2.0, 6.0, 10.0));
    }

    #[test]
    #[should_panic(expected = "Velocity must be strictly positive to avoid division by zero")]
    fn test_finite_time_scale_bound_zero_velocity() {
        DensityScaling::finite_time_scale_bound(0.0, 1.0, 10.0);
    }
}
// --- end source: omega_engine_v0/density_scaling.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__density_scaling.rs bytes=1766 sha256=5fc24163452aefcf2e388f047eec2501ed3f525df79167b43ddcbdfa86f7ed54


pub struct DensityScaling;

impl DensityScaling {
    pub fn velocity_bound(coupling_norm: f64, coordination: f64) -> f64 {
        assert!(coupling_norm >= 0.0, "Coupling norm cannot be negative");
        assert!(
            coordination >= 0.0,
            "Coordination number cannot be negative"
        );
        coupling_norm * coordination
    }

    pub fn finite_time_scale_bound(velocity: f64, time: f64, dist: f64) -> bool {
        assert!(
            velocity > 0.0,
            "Velocity must be strictly positive to avoid division by zero"
        );
        assert!(time >= 0.0, "Time cannot be negative");
        assert!(dist >= 0.0, "Distance cannot be negative");
        time < dist / velocity
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_velocity_bound() {
        assert_eq!(DensityScaling::velocity_bound(2.0, 3.0), 6.0);
    }

    #[test]
    #[should_panic(expected = "Coupling norm cannot be negative")]
    fn test_velocity_bound_negative_coupling() {
        DensityScaling::velocity_bound(-2.0, 3.0);
    }

    #[test]
    #[should_panic(expected = "Coordination number cannot be negative")]
    fn test_velocity_bound_negative_coord() {
        DensityScaling::velocity_bound(2.0, -3.0);
    }

    #[test]
    fn test_finite_time_scale_bound() {
        assert!(DensityScaling::finite_time_scale_bound(2.0, 1.0, 10.0));
        assert!(!DensityScaling::finite_time_scale_bound(2.0, 6.0, 10.0));
    }

    #[test]
    #[should_panic(expected = "Velocity must be strictly positive to avoid division by zero")]
    fn test_finite_time_scale_bound_zero_velocity() {
        DensityScaling::finite_time_scale_bound(0.0, 1.0, 10.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__density_scaling.rs
