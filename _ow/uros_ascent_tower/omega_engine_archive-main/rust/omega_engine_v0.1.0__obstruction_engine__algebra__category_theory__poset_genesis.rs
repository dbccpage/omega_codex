use crate::obstruction_engine::types::finite_causal_poset::{
    CausalResidue, DistinctionNode, RegionId,
};
use std::hash::Hash;

pub trait PosetGenesis: Sized {
    type Distinction;
    type Region: Eq + Hash;
    fn from_distinctions(distinctions: &[Self::Distinction]) -> Self;
    fn causal_residue(&self) -> CausalResidue<Self::Distinction>;
    fn regions(&self) -> &[Self::Region];
    fn contains(&self, inner: &Self::Region, outer: &Self::Region) -> bool;
    fn depth(&self) -> usize;
}

pub trait BoundaryNamer {
    fn outside(&self) -> RegionId;
    fn inside(&self) -> RegionId;
    fn boundary(&self) -> RegionId;
}

impl BoundaryNamer for DistinctionNode {
    fn outside(&self) -> RegionId {
        RegionId(format!("0_{}", self.id))
    }
    fn inside(&self) -> RegionId {
        RegionId(format!("1_{}", self.id))
    }
    fn boundary(&self) -> RegionId {
        RegionId(format!("∂_{}", self.id))
    }
}
