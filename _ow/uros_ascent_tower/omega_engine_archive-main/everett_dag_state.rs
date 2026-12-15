use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EverettNodeId(pub String);

impl fmt::Display for EverettNodeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl From<String> for EverettNodeId {
    fn from(value: String) -> Self {
        Self(value)
    }
}

impl From<&str> for EverettNodeId {
    fn from(value: &str) -> Self {
        Self(value.to_string())
    }
}

#[derive(Debug, Clone)]
pub struct EverettNode {
    pub id: EverettNodeId,
    pub amplitude: f64,
    pub configuration_sign_field: Vec<i8>,
    pub child_indices: Vec<usize>,
}

/// Arena-allocated storage for Everett many-worlds DAG nodes.
/// Consolidated from search_everett_arena.rs — co-located with node types.
#[derive(Debug, Clone, Default)]
pub struct EverettArena {
    pub nodes: Vec<EverettNode>,
}
