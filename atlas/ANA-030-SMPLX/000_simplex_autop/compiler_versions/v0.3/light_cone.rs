//! --- yaml
//! title: distributed_light_cone
//! file_name: light_cone.rs
//! file_location: omega_core/src/compiler/light_cone.rs
//! ---
//! Upgrade 12: Distributed Light-Cone Propagation [Paper 027]
//!
//! Secures local causal constraints bounded by the Lieb-Robinson velocity ($v_{LR}$) of the
//! causal spacetime presheaf across concurrent distributed compute engines.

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
