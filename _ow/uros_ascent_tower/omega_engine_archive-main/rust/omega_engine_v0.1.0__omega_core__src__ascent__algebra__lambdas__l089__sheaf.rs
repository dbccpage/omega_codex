// --- yaml
// title: l000_sheaf
// file_name: sheaf.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/sheaf.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Sheaf Cohomology Types
//!
//! Simple data structs for sheaf cohomology results.
//! The actual SVD computation lives in Meta-32.

use serde::{Deserialize, Serialize};

/// A task sheaf edge: two configs a process cannot distinguish.
#[derive(Debug, Clone)]
pub struct SheafEdge {
    pub config_g: usize,
    pub config_h: usize,
    pub process_id: usize,
}

/// Sheaf cohomology computation result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafCohomologyResult {
    pub c0_dim: usize,
    pub c1_dim: usize,
    pub h0_dim: usize,
    pub has_obstruction: bool,
    pub singular_values: Vec<f64>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sheaf_edge_construction() {
        let edge = SheafEdge {
            config_g: 0,
            config_h: 1,
            process_id: 42,
        };
        assert_eq!(edge.config_g, 0);
        assert_eq!(edge.config_h, 1);
        assert_eq!(edge.process_id, 42);
    }

    #[test]
    fn test_sheaf_edge_clone() {
        let edge = SheafEdge {
            config_g: 3,
            config_h: 7,
            process_id: 1,
        };
        let cloned = edge.clone();
        assert_eq!(cloned.config_g, edge.config_g);
        assert_eq!(cloned.config_h, edge.config_h);
        assert_eq!(cloned.process_id, edge.process_id);
    }

    #[test]
    fn test_sheaf_edge_debug_format() {
        let edge = SheafEdge {
            config_g: 0,
            config_h: 1,
            process_id: 0,
        };
        let debug_str = format!("{:?}", edge);
        assert!(debug_str.contains("SheafEdge"));
        assert!(debug_str.contains("config_g"));
    }

    #[test]
    fn test_cohomology_result_no_obstruction() {
        let result = SheafCohomologyResult {
            c0_dim: 5,
            c1_dim: 4,
            h0_dim: 1,
            has_obstruction: false,
            singular_values: vec![1.0, 2.0, 3.0, 4.0],
        };
        assert_eq!(result.c0_dim, 5);
        assert_eq!(result.c1_dim, 4);
        assert_eq!(result.h0_dim, 1);
        assert!(!result.has_obstruction);
        assert_eq!(result.singular_values.len(), 4);
    }

    #[test]
    fn test_cohomology_result_with_obstruction() {
        let result = SheafCohomologyResult {
            c0_dim: 3,
            c1_dim: 3,
            h0_dim: 0,
            has_obstruction: true,
            singular_values: vec![1.5, 2.5, 3.5],
        };
        assert!(result.has_obstruction);
        assert_eq!(result.h0_dim, 0);
    }

    #[test]
    fn test_cohomology_result_serialization_roundtrip() {
        let result = SheafCohomologyResult {
            c0_dim: 10,
            c1_dim: 8,
            h0_dim: 2,
            has_obstruction: false,
            singular_values: vec![0.5, 1.5, 2.5],
        };
        let json = serde_json::to_string(&result).expect("serialize");
        let deserialized: SheafCohomologyResult = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(deserialized.c0_dim, result.c0_dim);
        assert_eq!(deserialized.c1_dim, result.c1_dim);
        assert_eq!(deserialized.h0_dim, result.h0_dim);
        assert_eq!(deserialized.has_obstruction, result.has_obstruction);
        assert_eq!(
            deserialized.singular_values.len(),
            result.singular_values.len()
        );
        deserialized
            .singular_values
            .iter()
            .zip(&result.singular_values)
            .for_each(|(a, b)| {
                assert!((a - b).abs() < 1e-10);
            });
    }

    #[test]
    fn test_cohomology_result_empty_singular_values() {
        let result = SheafCohomologyResult {
            c0_dim: 0,
            c1_dim: 0,
            h0_dim: 0,
            has_obstruction: true,
            singular_values: vec![],
        };
        assert!(result.singular_values.is_empty());
    }
}
