//! ir.rs
//!
//! Intermediate Representation (IR) with Subobject Classifier (Ω) logic.

use serde::{Serialize, Deserialize};
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ProofTerm {
    Axiom(String),
    UnificationStep { left: Box<Node>, right: Box<Node>, result: Box<OmegaTruthValue> },
    Hypothesis { name: String, value: Box<Node> },
    Cut { lemma: Box<ProofTerm>, instantiation: HashMap<String, Node> },
    Induction { base: Box<ProofTerm>, step: Box<ProofTerm> },
    Contradiction { cycle: Vec<String> },
    Deferred { reason: String },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum OmegaTruthValue {
    True,
    False,
    Unknown,
    Partial {
        confidence: f32,
        justification: Vec<String>,
        proof: Option<ProofTerm>,
    },
    Contradiction {
        cycle: Vec<String>,
        proof: Option<ProofTerm>,
    },
    Deferred {
        dependency: String,
        proof: Option<ProofTerm>,
    },
}

impl OmegaTruthValue {
    pub fn and(self, other: Self) -> Self {
        match (&self, &other) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, x) | (x, Self::True) => x.clone(),
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Partial { .. }, Self::Partial { .. }) => {
                Self::Partial {
                    confidence: self.confidence().min(other.confidence()),
                    justification: [self.justifications(), other.justifications()].concat(),
                    proof: None,
                }
            }
            (Self::Deferred { .. }, x) | (x, Self::Deferred { .. }) => x.clone(),
            (Self::Contradiction { .. }, _) | (_, Self::Contradiction { .. }) => {
                Self::Contradiction { cycle: vec![], proof: None }
            }
        }
    }

    pub fn or(self, other: Self) -> Self {
        match (&self, &other) {
            (Self::True, _) | (_, Self::True) => Self::True,
            (Self::False, x) | (x, Self::False) => x.clone(),
            _ => Self::Unknown,
        }
    }

    pub fn implies(self, other: Self) -> Self {
        if self.is_false() { Self::True } else { other }
    }

    pub fn is_false(&self) -> bool {
        matches!(self, Self::False | Self::Contradiction { .. })
    }

    pub fn is_true(&self) -> bool {
        matches!(self, Self::True)
    }

    pub fn then_true(self) -> Self {
        if self.is_true() { Self::True } else { Self::False }
    }

    fn confidence(&self) -> f32 {
        match self {
            Self::True => 1.0,
            Self::False => 0.0,
            Self::Unknown => 0.5,
            Self::Partial { confidence, .. } => *confidence,
            Self::Contradiction { .. } => 0.0,
            Self::Deferred { .. } => 0.3,
        }
    }

    fn justifications(&self) -> Vec<String> {
        match self {
            Self::Partial { justification, .. } => justification.clone(),
            _ => vec![],
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default, PartialEq)]
pub struct OmegaMetadata {
    pub truth_value: Option<OmegaTruthValue>,
    pub properties: HashMap<String, String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Span {
    pub line_start: usize,
    pub col_start: usize,
    pub line_end: usize,
    pub col_end: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum Node {
    Module {
        name: String,
        body: Vec<Node>,
        meta: OmegaMetadata,
        span: Option<Span>,
    },
    Function {
        name: String,
        args: Vec<String>,
        body: Vec<Node>,
        decorators: Vec<String>,
        meta: OmegaMetadata,
        span: Option<Span>,
    },
    Class {
        name: String,
        body: Vec<Node>,
        decorators: Vec<String>,
        meta: OmegaMetadata,
        span: Option<Span>,
    },
    Call {
        func: String,
        args: Vec<String>,
        meta: OmegaMetadata,
        span: Option<Span>,
    },
    Literal {
        value: String,
        kind: LiteralKind,
        meta: OmegaMetadata,
        span: Option<Span>,
    },
    Import {
        module: String,
        names: Vec<String>,
        meta: OmegaMetadata,
        span: Option<Span>,
    },
    Hole {
        name: String,
        expected: LiteralKind,
    },
    Var(String),
    Const(f64),
    App(Box<Node>, Vec<Node>),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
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

impl Node {
    pub fn is_integer(&self) -> bool {
        match self {
            Node::Const(v) => v.fract() == 0.0,
            _ => false,
        }
    }
    
    pub fn is_float(&self) -> bool {
        match self {
            Node::Const(_) => true,
            _ => false,
        }
    }
}
