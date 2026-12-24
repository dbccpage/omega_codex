//! --- yaml
//! title: ir
//! file_name: ir.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/ir.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use serde::{Serialize, Deserialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Node {
    Module {
        name: String,
        body: Vec<Node>,
    },
    Function {
        name: String,
        args: Vec<String>,
        body: Vec<Node>,
        decorators: Vec<String>,
    },
    Class {
        name: String,
        body: Vec<Node>,
        decorators: Vec<String>,
    },
    Call {
        func: String,
        args: Vec<String>,
    },
    Literal {
        value: String,
        kind: LiteralKind,
        line: usize,
    },
    Import {
        module: String,
        names: Vec<String>,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum LiteralKind {
    String,
    Integer,
    Float,
    Boolean,
    None,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IR {
    pub file_path: String,
    pub root: Node,
}
