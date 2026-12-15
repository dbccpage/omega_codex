//! Morphism registry diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - generator bias
//! - search pruning
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use crate::obstruction_engine::runtime::morphism_registry::MorphismRegistry;
use std::any::TypeId;
use std::collections::{HashMap, HashSet};

pub struct MorphismRegistryDiagnostic;

impl MorphismRegistryDiagnostic {
    /// Diagnostic only: set of all types appearing in the registry.
    pub fn type_universe_observable(registry: &MorphismRegistry) -> HashSet<TypeId> {
        let mut types = HashSet::new();

        for m in &registry.morphisms {
            types.insert(m.source_type);
            types.insert(m.target_type);
        }

        types
    }

    /// Diagnostic only: mapping from TypeId → name.
    pub fn type_names_observable(registry: &MorphismRegistry) -> HashMap<TypeId, &'static str> {
        let mut names = HashMap::new();

        for m in &registry.morphisms {
            names.insert(m.source_type, m.source_name);
            names.insert(m.target_type, m.target_name);
        }

        names
    }
}

#[deprecated(note = "Use MorphismRegistryDiagnostic; diagnostics only.")]
pub type MorphismGraphAnalysis = MorphismRegistryDiagnostic;
