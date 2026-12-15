/// Name-level category objects.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObjName(pub String);

/// Name-level category morphisms.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MorName(pub String);

/// A category object represented by a symbolic name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub ObjName);

impl Obj {
    pub fn new(name: impl Into<String>) -> Self {
        Self(ObjName(name.into()))
    }

    pub fn name(&self) -> &str {
        &self.0 .0
    }
}

/// A category morphism represented by a symbolic name and symbolic boundaries.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub name: MorName,
    pub src: ObjName,
    pub tgt: ObjName,
}

impl Mor {
    pub fn new(name: impl Into<String>, src: impl Into<String>, tgt: impl Into<String>) -> Self {
        Self {
            name: MorName(name.into()),
            src: ObjName(src.into()),
            tgt: ObjName(tgt.into()),
        }
    }
}
