use crate::obstruction_engine::types::everett_dag_state::EverettNodeId;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Term {
    pub name: String,
    pub is_zombie: bool,
}

impl Term {
    pub fn unbound(name: &str) -> Self {
        Self {
            name: name.to_string(),
            is_zombie: false, // Default to not zombie unless specified
        }
    }

    pub fn is_zombie(&self) -> bool {
        self.is_zombie
    }

    pub fn is_wellformed(&self) -> bool {
        !self.name.is_empty() && !self.is_zombie
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Path {
    pub source: Term,
    pub target: Term,
    pub dimension: usize,
    pub has_witness: bool,
    pub connected: bool,
}

impl Path {
    pub fn new(source: Term, target: Term) -> Self {
        Self {
            source,
            target,
            dimension: 1,
            has_witness: true,
            connected: true,
        }
    }

    pub fn with_dimension(mut self, dimension: usize) -> Self {
        self.dimension = dimension;
        self
    }

    pub fn is_reflexive(&self) -> bool {
        self.source == self.target
    }

    pub fn has_witness(&self) -> bool {
        self.has_witness
    }

    pub fn is_connected(&self) -> bool {
        self.connected
    }

    pub fn is_loop(&self) -> bool {
        self.is_reflexive()
    }

    pub fn type_arity(&self) -> usize {
        1
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Boundary {
    pub faces: Vec<Path>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructuralCandidate {
    Term(Term),
    Path(Path),
    Boundary(Boundary),
    Topology(Vec<Path>),
    TypeUniverse,
}

impl StructuralCandidate {
    pub fn summary(&self) -> String {
        match self {
            Self::Term(t) => format!("Term({})", t.name),
            Self::Path(p) => format!("Path({} → {})", p.source.name, p.target.name),
            Self::Boundary(b) => format!("Boundary({} faces)", b.faces.len()),
            Self::Topology(t) => format!("Topology({} paths)", t.len()),
            Self::TypeUniverse => "TypeUniverse".to_string(),
        }
    }

    pub fn shape_signature(&self) -> String {
        match self {
            Self::Term(t) if t.is_zombie() => "Term(Zombie)".to_string(),
            Self::Term(_) => "Term(Valid)".to_string(),
            Self::Path(p) => format!(
                "Path({}→{})",
                if p.source.is_zombie() {
                    "Zombie"
                } else {
                    "Valid"
                },
                if p.target.is_zombie() {
                    "Zombie"
                } else {
                    "Valid"
                }
            ),
            Self::Boundary(b) => format!("Boundary({})", b.faces.len()),
            Self::Topology(t) => format!("Topology({})", t.len()),
            Self::TypeUniverse => "TypeUniverse".to_string(),
        }
    }
}

impl From<Term> for StructuralCandidate {
    fn from(term: Term) -> Self {
        Self::Term(term)
    }
}

impl From<Path> for StructuralCandidate {
    fn from(path: Path) -> Self {
        Self::Path(path)
    }
}

#[derive(Debug, Clone)]
pub struct GenerationContext {
    pub dimension: usize,
    pub active_terms: Vec<Term>,
}

impl Default for GenerationContext {
    fn default() -> Self {
        Self {
            dimension: 1,
            active_terms: vec![],
        }
    }
}

impl GenerationContext {
    pub fn with_max_dim(mut self, dim: usize) -> Self {
        self.dimension = dim;
        self
    }
}

pub trait TypeSystem {
    fn infer_type(&self, term: &Term) -> Result<String, String>;
    fn allows_loops(&self, arity: usize) -> Result<(), String>;
}
