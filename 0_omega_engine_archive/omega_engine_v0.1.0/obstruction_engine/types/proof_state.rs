use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Permutation {
    elements: Vec<usize>,
}

impl Permutation {
    pub fn new(elements: Vec<usize>) -> Self {
        Self { elements }
    }

    pub fn elements(&self) -> &[usize] {
        &self.elements
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Goal {
    ComputeSign,
    Verify,
    Decompose,
}

impl Goal {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::ComputeSign => "compute_sign",
            Self::Verify => "verify",
            Self::Decompose => "decompose",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MathObjectKind {
    Permutation,
    Cluster,
    Lattice,
    Bond,
    Worldline,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MathObject {
    kind: MathObjectKind,
    label: String,
}

impl MathObject {
    pub fn new(kind: MathObjectKind, label: impl Into<String>) -> Self {
        Self {
            kind,
            label: label.into(),
        }
    }

    pub fn kind(&self) -> &MathObjectKind {
        &self.kind
    }

    pub fn label(&self) -> &str {
        &self.label
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofState {
    objects: Vec<MathObject>,
    goals: Vec<Goal>,
    metadata: BTreeMap<String, String>,
}

impl ProofState {
    pub fn new(
        objects: Vec<MathObject>,
        goals: Vec<Goal>,
        metadata: BTreeMap<String, String>,
    ) -> Self {
        Self {
            objects,
            goals,
            metadata,
        }
    }

    pub fn objects(&self) -> &[MathObject] {
        &self.objects
    }

    pub fn goals(&self) -> &[Goal] {
        &self.goals
    }

    pub fn remove_goal(&mut self, goal: &Goal) {
        if let Some(index) = self.goals.iter().position(|candidate| candidate == goal) {
            self.goals.remove(index);
        }
    }

    pub fn set_metadata(&mut self, key: &str, value: &str) {
        self.metadata.insert(key.to_string(), value.to_string());
    }
}
