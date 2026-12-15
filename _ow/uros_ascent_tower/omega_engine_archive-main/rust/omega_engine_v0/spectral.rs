//! --- yaml
//! title: spectral
//! file_name: spectral.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/spectral.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use std::collections::{HashMap, HashSet};
use pyo3::prelude::*;

/// Λ_dasein: Master Contextual Truth Kernel
/// Implements Spectral Presheaf logic for context-dependent truth.
///
/// Concepts:
/// - Spectral Presheaf (Sigma): Replaces global phase space with local contexts.
/// - Context (V): A commutative sub-algebra where system behaves classically.
/// - Daseinisation (delta): Mapping global claims to local truths.
/// - Sieve: Truth value (collection of contexts).

#[pyclass]
#[derive(Clone, Debug)]
pub struct Context {
    pub name: String,
    pub sub_contexts: Vec<String>, // Defines the partial order (V' < V)
}

#[pymethods]
impl Context {
    #[new]
    fn new(name: String, sub_contexts: Option<Vec<String>>) -> Self {
        Context {
            name,
            sub_contexts: sub_contexts.unwrap_or_default(),
        }
    }
    
    fn __repr__(&self) -> String {
        format!("Context(name='{}', subs={:?})", self.name, self.sub_contexts)
    }
}

#[pyclass]
pub struct SpectralPresheaf {
    contexts: HashMap<String, Context>,
    // Mapping: ContextID -> Set of Propositions (Strings) that are TRUE in this context.
    local_truths: HashMap<String, HashSet<String>>,
}

#[pymethods]
impl SpectralPresheaf {
    #[new]
    fn new() -> Self {
        SpectralPresheaf {
            contexts: HashMap::new(),
            local_truths: HashMap::new(),
        }
    }

    /// Register a new classical context (V).
    fn register_context(&mut self, name: String, sub_contexts: Option<Vec<String>>) {
        let ctx = Context {
            name: name.clone(),
            sub_contexts: sub_contexts.unwrap_or_default(),
        };
        self.contexts.insert(name, ctx);
    }

    /// Assert that a proposition is true within a specific context.
    fn assert_truth(&mut self, context: String, proposition: String) {
        self.local_truths.entry(context).or_default().insert(proposition);
    }

    /// Outer Daseinisation (delta^o): Approximation from above.
    /// Returns the Sieve (list of contexts) where the proposition is valid.
    /// In TQT, if P is true at V, it is true at all V' < V.
    fn dasein_outer(&self, proposition: String, context: String) -> PyResult<Vec<String>> {
        let mut sieve = Vec::new();
        
        // 1. Check if true in the requested context
        if self.check_local(&context, &proposition) {
            sieve.push(context.clone());
            // 2. If true, include all sub-contexts (monotonicity of truth)
            if let Some(ctx) = self.contexts.get(&context) {
                // Determine recursive closure of sub-contexts
                let subs = self.get_all_subcontexts(&context);
                sieve.extend(subs);
            }
        }
        
        // Remove duplicates and return
        sieve.sort();
        sieve.dedup();
        Ok(sieve)
    }

    /// Inner Daseinisation (delta^i): Approximation from below.
    fn dasein_inner(&self, proposition: String, context: String) -> PyResult<Vec<String>> {
        // For now, mirroring outer logic until we have full entailment graph.
        self.dasein_outer(proposition, context)
    }
}

impl SpectralPresheaf {
    fn check_local(&self, context: &str, proposition: &str) -> bool {
        self.local_truths.get(context)
            .map(|set| set.contains(proposition))
            .unwrap_or(false)
    }

    fn get_all_subcontexts(&self, root_context: &str) -> Vec<String> {
        let mut result = Vec::new();
        let mut stack = vec![root_context.to_string()];
        
        while let Some(current) = stack.pop() {
            if let Some(ctx) = self.contexts.get(&current) {
                for sub in &ctx.sub_contexts {
                    result.push(sub.clone());
                    stack.push(sub.clone());
                }
            }
        }
        result
    }
}
