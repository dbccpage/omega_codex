use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureLoop {
    pub basepoint: String,
    pub path_states: Vec<String>,
    pub operations: Vec<String>,
}
