// --- yaml
// title: l000_hunter
// file_name: hunter.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/hunter.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Hunter & Builder Faculty Types
//!
//! Types produced by the Hunter (gap detection) and Builder (Kolmogorov
//! compression) faculties. These classify the Tower's dark matter and
//! structural efficiency.

use serde::{Deserialize, Serialize};

// ============================================================================
// Hunter Faculty Types
// ============================================================================

/// A Lambda that exists in the master registry but has no directory on disk.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MissingLambda {
    pub id: u32,
    pub name: String,
    pub tier: u32,
    /// The synthesized prompt Pontius Pilate would send to the Omega Machine.
    pub synthesis_prompt: String,
}

/// A Lambda directory on disk with no entry in the master registry.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrphanLambda {
    pub id: String,
    pub loc: usize,
}

// ============================================================================
// Builder Faculty Types (Kolmogorov Compression)
// ============================================================================

/// Kolmogorov compression metrics for the Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KolmogorovMetrics {
    /// Total LOC across all Lambdas
    pub total_loc: usize,
    /// Number of Lambdas on disk
    pub lambda_count: usize,
    /// Average LOC per Lambda — lower is more compressed
    pub avg_loc_per_lambda: f64,
    /// Ratio of shared trait implementations to total functions
    pub structural_reuse_ratio: f64,
    /// Count of `impl` blocks detected (shared structure)
    pub impl_block_count: usize,
    /// Count of unique trait implementations (`impl Trait for Type`)
    pub trait_impl_count: usize,
    /// Estimated Kolmogorov proxy: LOC / (trait_impls + 1)
    /// Lower = more compressed. A tower that reuses categorical
    /// primitives (Functor, Monad, Adjunction) will score low.
    pub compression_ratio: f64,
}

// ============================================================================
// Registry Drift
// ============================================================================

/// A change detected between disk state and master registry.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum RegistryDrift {
    /// Lambda exists on disk but NOT in master_registry.yaml (Abadonna added it)
    Addition { id: u32, dir_name: String },
    /// Lambda exists in master_registry.yaml but NOT on disk (someone deleted it)
    Deletion { id: u32, name: String, tier: u32 },
}
