//! --- yaml
//! title: acset
//! file_name: acset.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/acset.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use pyo3::prelude::*;
use std::collections::HashMap;

/// Master Categorical Data Kernel (Lambda_acset)
/// Implements Attributed C-Sets (Acsets) for rigorous data management.
///
/// Principles:
/// 1. Schema as Category: Objects (Entities) and Morphisms (relations).
/// 2. Data as Functor: Mapping from Schema to Sets/Functions.
/// 3. No Dangling Keys: Topological integrity enforced by type/logic.
/// 4. Algorithms for Free: Joins derived from Limits.

#[pyclass]
#[derive(Clone, Debug)]
pub struct Schema {
    pub entities: Vec<String>,
    pub relations: HashMap<String, (String, String)>, // Name -> (Dom, Cod)
    pub attributes: HashMap<String, (String, String)>, // Name -> (Dom, Type)
}

#[pymethods]
impl Schema {
    #[new]
    fn new() -> Self {
        Schema {
            entities: Vec::new(),
            relations: HashMap::new(),
            attributes: HashMap::new(),
        }
    }
    
    fn add_entity(&mut self, name: String) {
        if !self.entities.contains(&name) {
            self.entities.push(name);
        }
    }
    
    fn add_relation(&mut self, name: String, dom: String, cod: String) {
        self.relations.insert(name, (dom, cod));
    }
    
    fn __repr__(&self) -> String {
        format!("Schema(entities={:?}, relations={:?})", self.entities, self.relations)
    }
}

/// The Data Kernel (Functor F: S -> Set)
#[pyclass]
pub struct Acset {
    schema: Schema, 
    // parts: Entity -> Count (Size of the Set for that Object)
    parts: HashMap<String, usize>,
    // subparts: Relation -> Vector of Foreign Keys (Functions)
    // Stored as dense vectors [index -> target_index]
    subparts: HashMap<String, Vec<usize>>,
}

#[pymethods]
impl Acset {
    #[new]
    fn new(schema: Schema) -> Self {
        Acset {
            schema,
            parts: HashMap::new(),
            subparts: HashMap::new(),
        }
    }

    /// The Insert Morphism (Functorial Mapping)
    /// Adds a new object to the set of an Entity.
    fn add_part(&mut self, entity: String) -> PyResult<usize> {
        if !self.schema.entities.contains(&entity) {
             return Err(PyErr::new::<pyo3::exceptions::PyValueError, _>(
                format!("Entity '{}' not defined in Schema.", entity)
            ));
        }
        
        let count = self.parts.entry(entity).or_insert(0);
        let id = *count;
        *count += 1;
        Ok(id)
    }

    /// The Update Morphism (Setting a foreign key)
    /// Enforces Topological Integrity (No Dangling Keys).
    fn set_subpart(&mut self, relation: String, row: usize, target: usize) -> PyResult<()> {
        let (dom, cod) = self.schema.relations.get(&relation)
            .ok_or_else(|| PyErr::new::<pyo3::exceptions::PyValueError, _>(
                format!("Relation '{}' not defined in Schema.", relation)
            ))?;
            
        // Check Domain bounds
        let dom_size = *self.parts.get(dom).unwrap_or(&0);
        if row >= dom_size {
             return Err(PyErr::new::<pyo3::exceptions::PyIndexError, _>(
                format!("Row {} out of bounds for entity '{}' (size {})", row, dom, dom_size)
            ));
        }
        
        // Check Codomain bounds (The Sheaf Condition / Reference Integrity)
        // A function f: A -> B must map every a in A to a valid b in B.
        let cod_size = *self.parts.get(cod).unwrap_or(&0);
        if target >= cod_size {
             return Err(PyErr::new::<pyo3::exceptions::PyValueError, _>(
                format!("Topological Tear: Target ID {} does not exist in codomain '{}' (size {})", target, cod, cod_size)
            ));
        }
        
        // Store
        let column = self.subparts.entry(relation.clone()).or_default();
        if column.len() <= row {
            // Resize vector to accommodate new row. 
            // In a real sparse matrix or rigorous implementation, we might handle this differently.
            // For dense vectors, we pad. Default 0 is risky if 0 is valid ID. 
            // Better to initialize or enforce order.
            // Using 0 as placeholder for now.
            column.resize(row + 1, 0);
        }
        column[row] = target;
        
        Ok(())
    }

    /// ALGORITHMS FOR FREE: Query as Limit
    /// Computes the Pullback (Join) of a query diagram.
    fn limit(&self, _diagram_json: String) -> PyResult<Acset> {
        // Limit calculation stub.
        // Returns a new Acset containing the query result.
        let result_schema = self.schema.clone(); // Result schema derived from query
        Ok(Acset::new(result_schema))
    }

    /// ALGORITHMS FOR FREE: Migration as Kan Extension
    /// Computes the Left Kan Extension (Sigma_F) along a functor.
    fn migrate(&self, target_schema: Schema, _mapping_json: String) -> PyResult<Acset> {
        // Migration logic stub.
        Ok(Acset::new(target_schema))
    }
}
