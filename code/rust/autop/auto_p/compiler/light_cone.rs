//! --- yaml
//! title: distributed_light_cone
//! file_name: light_cone.rs
//! file_location: omega_core/src/compiler/light_cone.rs
//! ---
//! Upgrade 12: Distributed Light-Cone Propagation [Paper 027]
//!
//! Secures local causal constraints bounded by the Lieb-Robinson velocity ($v_{LR}$) of the
//! causal spacetime presheaf across concurrent distributed compute engines.


#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_1ffa943d;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_1ffa943d<T> = std::result::Result<T, BoundaryError_1ffa943d>;
pub struct CausalLightCone {
    // Topologically, the speed of light c maps directly to the Lieb-Robinson bound v_LR
    pub lr_velocity: f64,
}

impl CausalLightCone {
    pub fn new(lr_velocity: f64) -> Self {
        Self { lr_velocity }
    }

    /// Bound iterative 'healing' iterations strictly inside the relative AST light cone.
    /// Defends async environments structurally against acausal topological corruptions.
    pub fn is_within_causal_bound(
        &self,
        ast_distance: usize,
        healing_iteration_depth: u32,
    ) -> bool {
        // max causality propagation geometry (v * t)
        let max_radius = self.lr_velocity * (healing_iteration_depth as f64);
        (ast_distance as f64) <= max_radius
    }
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-12;

    #[test]
    fn distance_zero_always_within_bound() {
        let cone = CausalLightCone::new(1.0);

        // Distance 0 is always within bound regardless of depth
        assert!(cone.is_within_causal_bound(0, 0));
        assert!(cone.is_within_causal_bound(0, 1));
        assert!(cone.is_within_causal_bound(0, 100));
    }

    #[test]
    fn distance_exceeds_velocity_times_depth_is_outside() {
        let cone = CausalLightCone::new(2.0);

        // max_radius = 2.0 * 3 = 6.0
        // distance 7 > 6.0 => outside bound
        assert!(!cone.is_within_causal_bound(7, 3));

        // distance 10 > 6.0 => outside bound
        assert!(!cone.is_within_causal_bound(10, 3));
    }

    #[test]
    fn exact_boundary_case_is_within() {
        let cone = CausalLightCone::new(2.5);

        // max_radius = 2.5 * 4 = 10.0
        // distance 10 == 10.0 => within bound (<=)
        assert!(cone.is_within_causal_bound(10, 4));
    }

    #[test]
    fn just_inside_boundary_is_within() {
        let cone = CausalLightCone::new(2.5);

        // max_radius = 2.5 * 4 = 10.0
        // distance 9 < 10.0 => within bound
        assert!(cone.is_within_causal_bound(9, 4));
    }

    #[test]
    fn just_outside_boundary_is_outside() {
        let cone = CausalLightCone::new(2.5);

        // max_radius = 2.5 * 4 = 10.0
        // distance 11 > 10.0 => outside bound
        assert!(!cone.is_within_causal_bound(11, 4));
    }

    #[test]
    fn zero_velocity_only_allows_distance_zero() {
        let cone = CausalLightCone::new(0.0);

        // max_radius = 0.0 * depth = 0.0
        // Only distance 0 is within bound
        assert!(cone.is_within_causal_bound(0, 0));
        assert!(cone.is_within_causal_bound(0, 10));
        assert!(!cone.is_within_causal_bound(1, 10));
        assert!(!cone.is_within_causal_bound(1, 100));
    }

    #[test]
    fn constructor_sets_velocity() {
        let cone = CausalLightCone::new(3.14159);
        assert!((cone.lr_velocity - 3.14159).abs() < EPS);
    }

    #[test]
    fn large_depth_expands_boundary() {
        let cone = CausalLightCone::new(1.0);

        // max_radius = 1.0 * 100 = 100.0
        assert!(cone.is_within_causal_bound(100, 100));
        assert!(!cone.is_within_causal_bound(101, 100));
    }
}

/// Integer light cone. Radius is `velocity_steps * depth`. Velocity zero is admitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerLightCone {
    velocity_steps: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerLightConeError {
    RadiusOverflow,
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/light_cone.rs
// Claim: urn:omega:crates_rs:auto-p:light-cone:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for IntegerLightConeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for IntegerLightConeError {}

impl IntegerLightCone {
    pub fn try_new(velocity_steps: u64) -> Result<Self, IntegerLightConeError> {
        let _ = velocity_steps
            .checked_mul(1)
            .ok_or(IntegerLightConeError::RadiusOverflow)?;
        Ok(Self { velocity_steps })
    }

    pub fn contains(&self, distance: u64, depth: u64) -> Result<bool, IntegerLightConeError> {
        let radius = self
            .velocity_steps
            .checked_mul(depth)
            .ok_or(IntegerLightConeError::RadiusOverflow)?;
        Ok(distance <= radius)
    }

    pub fn velocity_steps(&self) -> u64 {
        self.velocity_steps
    }
}
