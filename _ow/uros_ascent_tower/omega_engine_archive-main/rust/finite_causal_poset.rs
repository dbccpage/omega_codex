use std::collections::HashSet;
use std::hash::Hash;

#[derive(Debug, Clone)]
pub struct CausalResidue<D> {
    pub sequence: Vec<D>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RegionId(pub String);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DistinctionNode {
    pub id: usize,
    pub parent_region: Option<RegionId>,
}

#[derive(Debug, Clone)]
pub struct CausalPoset {
    pub region_list: Vec<RegionId>,
    pub inclusions: HashSet<(RegionId, RegionId)>,
    pub residue: CausalResidue<DistinctionNode>,
}

pub struct Site<T>(pub std::marker::PhantomData<T>);
pub struct CohomologyGroup(pub usize);
pub trait PresheafMarker {}

impl CausalPoset {
    pub fn as_site(&self) -> Site<Self> {
        Site(std::marker::PhantomData)
    }
}
