// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__section.rs bytes=2494 sha256=38de159368e7657e6cb51b83a113c5ee793052fc9bd751197b23c6176b13389a
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SectionError {
    #[error("section contains non-finite value for node '{0}'")]
    NonFiniteValue(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct Section {
    pub(crate) values: HashMap<String, f64>,
}

impl Sealed for Section {}
impl BaseType for Section {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Section {
    pub fn new() -> Self {
        Self {
            values: HashMap::new(),
        }
    }

    pub fn from_values(values: HashMap<String, f64>) -> Result<Self, SectionError> {
        Self::new_validated(values)
    }

    pub fn new_validated(values: HashMap<String, f64>) -> Result<Self, SectionError> {
        for (node, value) in &values {
            if !value.is_finite() {
                return Err(SectionError::NonFiniteValue(node.clone()));
            }
        }
        Ok(Self { values })
    }

    pub fn values_mut(&mut self) -> &mut HashMap<String, f64> {
        &mut self.values
    }

    pub fn values(&self) -> &HashMap<String, f64> {
        &self.values
    }

    pub fn value(&self, node: &str) -> Option<f64> {
        self.values.get(node).copied()
    }

    pub fn insert(&mut self, node: String, value: f64) -> Result<Option<f64>, SectionError> {
        if !value.is_finite() {
            return Err(SectionError::NonFiniteValue(node));
        }
        Ok(self.values.insert(node, value))
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__section.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__section.rs bytes=919 sha256=bf82cd70f9d12cf6159e82b8197498bbba9c42cf4ae6858a874b79444c226df4
// Stub file: section.rs

use crate::obstruction_engine::types::{FinitePosetGraph, ObstructionError, Section};

pub fn section_to_vector(
    graph: &FinitePosetGraph,
    section: &Section,
) -> Result<Vec<f64>, ObstructionError> {
    if graph.node_index().len() != section.len() {
        return Err(ObstructionError::DimensionMismatch(
            "section cover is not exact".into(),
        ));
    }

    let mut values = vec![0.0; graph.num_nodes()];

    for (node, &index) in graph.node_index() {
        let value = section
            .value(node)
            .ok_or_else(|| ObstructionError::DimensionMismatch(format!("missing node {node}")))?;

        if !value.is_finite() {
            return Err(ObstructionError::NonFinite(format!(
                "non-finite section value at {node}"
            )));
        }

        values[index] = value;
    }

    Ok(values)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__section.rs
