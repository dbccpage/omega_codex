//! --- yaml
//! title: Code Quality Presheaf Structure
//! file_name: code_presheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/code_presheaf.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Implementation of the True Presheaf Structure in Sieve.
//! 
//! Transforms flat code violation lists into F: P^op -> Vect,
//! where the Poset is the module dependency graph (import-induced),
//! and restriction maps define defect propagation.

use std::collections::{HashMap, HashSet};

/// Tracks quantities of logic/physics violations as vectors across modules.
#[derive(Debug, Clone, Default)]
pub struct DefectVector {
    pub violation_counts: HashMap<String, u32>,
}

impl DefectVector {
    pub fn new() -> Self {
        Self { violation_counts: HashMap::new() }
    }

    pub fn add(&mut self, rule_id: &str, count: u32) {
        *self.violation_counts.entry(rule_id.to_string()).or_insert(0) += count;
    }

    /// L1 Norm for the defect vector.
    pub fn l1_norm(&self) -> u32 {
        self.violation_counts.values().sum()
    }
}

/// The base space (Poset) for the Code Category.
/// Edges represent module imports (A <- B implies A imports B).
#[derive(Debug, Clone)]
pub struct ModuleDependencyGraph {
    pub modules: HashSet<String>,
    /// Covering edges. (Importer, Imported)
    pub imports: Vec<(String, String)>,
}

impl ModuleDependencyGraph {
    pub fn new() -> Self {
        Self {
            modules: HashSet::new(),
            imports: Vec::new(),
        }
    }

    pub fn add_module(&mut self, name: &str) {
        self.modules.insert(name.to_string());
    }

    pub fn add_import(&mut self, importer: &str, imported: &str) {
        self.modules.insert(importer.to_string());
        self.modules.insert(imported.to_string());
        self.imports.push((importer.to_string(), imported.to_string()));
    }
}

/// Computes the presheaf topology over the dependency graph.
/// F: P^op -> Vect
pub struct ViolationPresheaf {
    pub graph: ModuleDependencyGraph,
    /// Local sections: maps module name to its isolated DefectVector.
    pub sections: HashMap<String, DefectVector>,
}

impl ViolationPresheaf {
    pub fn new(graph: ModuleDependencyGraph) -> Self {
        Self {
            graph,
            sections: HashMap::new(),
        }
    }

    pub fn set_local_section(&mut self, module: &str, vector: DefectVector) {
        self.sections.insert(module.to_string(), vector);
    }

    /// The import-induced restriction map r_{B,A}: F(B) -> F(A).
    /// Projects violations of the imported module into the importing module's vector space.
    pub fn restriction_map(&self, imported_vector: &DefectVector, _weight: f64) -> DefectVector {
        let mut projected = DefectVector::new();
        // Standard geometric constraint: defects flow upstream identically through imports.
        for (rule, count) in &imported_vector.violation_counts {
            projected.add(rule, *count);
        }
        projected
    }

    /// Evaluates the gluing condition across the module sheaf.
    /// Uses the formally defined L1 Coboundary Norm to calculate system-wide coherence limits.
    pub fn compute_coboundary_norm(&self) -> u32 {
        let mut total_defect = 0;

        for (importer, imported) in &self.graph.imports {
            let empty_vec = DefectVector::new();
            let val_importer = self.sections.get(importer).unwrap_or(&empty_vec);
            let val_imported = self.sections.get(imported).unwrap_or(&empty_vec);

            let restricted = self.restriction_map(val_imported, 1.0);

            // delta(s) = r_{imported, importer}(s(imported)) - s(importer)
            for (rule, r_count) in &restricted.violation_counts {
                // How much does the importer absorb vs original intent?
                let i_count = val_importer.violation_counts.get(rule).unwrap_or(&0);
                
                let delta = if r_count > i_count {
                    r_count - i_count
                } else {
                    i_count - r_count
                };

                total_defect += delta;
            }
        }

        total_defect
    }
}
