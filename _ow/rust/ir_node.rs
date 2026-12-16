use crate::obstruction_engine::types::literal_kind::LiteralKind;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    Module { body: Vec<Node> },
    Literal { kind: LiteralKind },
}
