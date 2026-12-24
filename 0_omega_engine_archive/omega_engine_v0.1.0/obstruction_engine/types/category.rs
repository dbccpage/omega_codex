/// Identifier-level category objects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObjId(pub u128);

/// Identifier-level category morphisms.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MorId(pub u128);

/// A category object represented only by its stable identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Obj {
    pub id: ObjId,
}

impl Obj {
    pub fn new(id: ObjId) -> Self {
        Self { id }
    }
}

/// A category morphism represented only by its stable identifier and boundaries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Mor {
    pub uuid: MorId,
    pub src: ObjId,
    pub tgt: ObjId,
}

impl Mor {
    pub fn new(uuid: MorId, src: ObjId, tgt: ObjId) -> Self {
        Self { uuid, src, tgt }
    }

    pub fn id(&self) -> MorId {
        self.uuid
    }
}
