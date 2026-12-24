//! # L221 — First-Order Signature
//!
//! A first-order signature Σ = (S, F, R) consists of:
//! - S: sorts (for multi-sorted logic)
//! - F: function symbols with arities
//! - R: relation symbols with arities
//!
//! ## Tower bridges
//! ```text
//! down → new (foundation of model theory)
//! up   → L222 (FO structure: interpretation of a signature)
//! ```

use serde::{Deserialize, Serialize};

/// A first-order signature.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Signature {
    pub name: String,
    /// Sorts.
    pub sorts: Vec<String>,
    /// Function symbols: (name, arity, input sorts, output sort).
    pub functions: Vec<FunctionSymbol>,
    /// Relation symbols: (name, arity, argument sorts).
    pub relations: Vec<RelationSymbol>,
    /// Constant symbols (0-ary functions).
    pub constants: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionSymbol {
    pub name: String,
    pub arity: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RelationSymbol {
    pub name: String,
    pub arity: usize,
}

impl Signature {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            sorts: vec![],
            functions: vec![],
            relations: vec![],
            constants: vec![],
        }
    }

    /// The signature of groups: (·, ⁻¹, e).
    pub fn group_signature() -> Self {
        let mut s = Self::new("Group");
        s.functions.push(FunctionSymbol {
            name: "·".to_string(),
            arity: 2,
        });
        s.functions.push(FunctionSymbol {
            name: "⁻¹".to_string(),
            arity: 1,
        });
        s.constants.push("e".to_string());
        s
    }

    /// The signature of linear orders: (<).
    pub fn order_signature() -> Self {
        let mut s = Self::new("LinearOrder");
        s.relations.push(RelationSymbol {
            name: "<".to_string(),
            arity: 2,
        });
        s
    }

    /// Total symbol count.
    pub fn symbol_count(&self) -> usize {
        self.functions.len() + self.relations.len() + self.constants.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_group_signature() {
        let s = Signature::group_signature();
        assert_eq!(s.functions.len(), 2);
        assert_eq!(s.constants.len(), 1);
    }
}
