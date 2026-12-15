
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Signature {
    pub name: String,
    pub sorts: Vec<String>,
    pub functions: Vec<FunctionSymbol>,
    pub relations: Vec<RelationSymbol>,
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

    pub fn order_signature() -> Self {
        let mut s = Self::new("LinearOrder");
        s.relations.push(RelationSymbol {
            name: "<".to_string(),
            arity: 2,
        });
        s
    }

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
