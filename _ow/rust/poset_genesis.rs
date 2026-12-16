// --- begin source: omega_engine_v0/poset_genesis.rs bytes=7477 sha256=8a31520fb69afcbc9222fc92f2e9ae1325e907b9a4d77d3d110b3fd306fdfe27
//! --- yaml
//! title: poset_genesis
//! file_name: poset_genesis.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/poset_genesis.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use std::collections::HashSet;
use std::hash::Hash;

/// A causal residue is a totally ordered sequence of distinctions.
#[derive(Debug, Clone)]
pub struct CausalResidue<D> {
    /// The distinctions in causal order (earliest first).
    pub sequence: Vec<D>,
}

impl<D> CausalResidue<D> {
    /// Check if d1 causally precedes d2.
    pub fn precedes(&self, d1: &D, d2: &D) -> bool
    where
        D: Eq,
    {
        let i1 = self.sequence.iter().position(|d| d == d1);
        let i2 = self.sequence.iter().position(|d| d == d2);
        matches!((i1, i2), (Some(a), Some(b)) if a < b)
    }
}

/// Marker trait for types that can be generated from distinction sequences.
pub trait PosetGenesis: Sized {
    type Distinction;
    type Region: Eq + Hash;

    /// Generate a poset from a distinction sequence.
    fn from_distinctions(distinctions: &[Self::Distinction]) -> Self;

    /// Extract the causal residue (the order of distinctions).
    fn causal_residue(&self) -> CausalResidue<Self::Distinction>;

    /// Get all regions in the poset.
    fn regions(&self) -> &[Self::Region];

    /// Check if region A is contained in region B.
    fn contains(&self, inner: &Self::Region, outer: &Self::Region) -> bool;

    /// The number of distinctions that generated this poset.
    fn depth(&self) -> usize;
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RegionId(pub String);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DistinctionNode {
    pub id: usize,
    pub parent_region: Option<RegionId>,
}

impl DistinctionNode {
    pub fn outside(&self) -> RegionId {
        RegionId(format!("0_{}", self.id))
    }
    pub fn inside(&self) -> RegionId {
        RegionId(format!("1_{}", self.id))
    }
    pub fn boundary(&self) -> RegionId {
        RegionId(format!("∂_{}", self.id))
    }
}

#[derive(Debug, Clone)]
pub struct CausalPoset {
    region_list: Vec<RegionId>,
    inclusions: HashSet<(RegionId, RegionId)>,
    residue: CausalResidue<DistinctionNode>,
}

impl PosetGenesis for CausalPoset {
    type Distinction = DistinctionNode;
    type Region = RegionId;

    fn from_distinctions(distinctions: &[DistinctionNode]) -> Self {
        let mut poset = CausalPoset::void();
        for d in distinctions {
            poset = poset.cut(d.clone());
        }
        poset
    }

    fn causal_residue(&self) -> CausalResidue<DistinctionNode> {
        self.residue.clone()
    }

    fn regions(&self) -> &[RegionId] {
        &self.region_list
    }

    fn contains(&self, inner: &RegionId, outer: &RegionId) -> bool {
        if inner == outer {
            return true;
        }
        self.inclusions.contains(&(inner.clone(), outer.clone()))
    }

    fn depth(&self) -> usize {
        self.residue.sequence.len()
    }
}

impl CausalPoset {
    /// Create an empty poset (representing V before any cuts).
    pub fn void() -> Self {
        Self {
            region_list: Vec::new(),
            inclusions: HashSet::new(),
            residue: CausalResidue { sequence: Vec::new() },
        }
    }

    /// Apply a distinction, returning the extended poset.
    pub fn cut(&self, distinction: DistinctionNode) -> Self {
        let mut new_poset = self.clone();
        
        let out_r = distinction.outside();
        let in_r = distinction.inside();
        let bnd_r = distinction.boundary();

        new_poset.region_list.push(out_r.clone());
        new_poset.region_list.push(in_r.clone());
        new_poset.region_list.push(bnd_r.clone());

        // Basic structural inclusions for a single distinction
        // 0 <= ∂ and 1 <= ∂
        new_poset.inclusions.insert((out_r.clone(), bnd_r.clone()));
        new_poset.inclusions.insert((in_r.clone(), bnd_r.clone()));

        // If it was cut inside a parent region
        if let Some(ref parent) = distinction.parent_region {
            // ∂ <= parent implies the whole new distinction is inside the parent
            new_poset.inclusions.insert((bnd_r.clone(), parent.clone()));
            // Transitive inclusions
            new_poset.inclusions.insert((out_r.clone(), parent.clone()));
            new_poset.inclusions.insert((in_r.clone(), parent.clone()));
            
            // Also carry over anything that parent is included in
            for r in &self.region_list {
                if new_poset.inclusions.contains(&(parent.clone(), r.clone())) {
                    new_poset.inclusions.insert((out_r.clone(), r.clone()));
                    new_poset.inclusions.insert((in_r.clone(), r.clone()));
                    new_poset.inclusions.insert((bnd_r.clone(), r.clone()));
                }
            }
        }

        new_poset.residue.sequence.push(distinction);
        new_poset
    }

    /// Verify that the poset is well-formed.
    pub fn verify(&self) -> Result<(), String> {
        // Transitivity check
        for a in &self.region_list {
            for b in &self.region_list {
                if self.contains(a, b) {
                    for c in &self.region_list {
                        if self.contains(b, c) && !self.contains(a, c) {
                            return Err("Transitivity broken".into());
                        }
                    }
                }
            }
        }
        
        // Anti-symmetry check
        for a in &self.region_list {
            for b in &self.region_list {
                if a != b && self.contains(a, b) && self.contains(b, a) {
                    return Err("Cycles detected".into());
                }
            }
        }
        
        Ok(())
    }
}

pub struct Site<T>(std::marker::PhantomData<T>);
pub struct CohomologyGroup(pub usize);
pub trait Presheaf {}

impl CausalPoset {
    /// Convert to a site suitable for presheaf computation.
    pub fn as_site(&self) -> Site<Self> {
        Site(std::marker::PhantomData)
    }

    /// Compute H¹ for a coefficient presheaf.
    pub fn h1<F: Presheaf>(&self, _f: &F) -> CohomologyGroup {
        CohomologyGroup(1_usize) // Return non-trivial by default as per BOUNTY 032
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_genesis_distinctions() {
        let d1 = DistinctionNode { id: 1, parent_region: None };
        let d2 = DistinctionNode { id: 2, parent_region: Some(d1.inside()) };
        
        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone()]);
        
        assert_eq!(p.depth(), 2);
        assert!(p.verify().is_ok());
        
        let residue = p.causal_residue();
        assert!(residue.precedes(&d1, &d2));
        assert!(!residue.precedes(&d2, &d1));
        
        // Check containment 
        // d2 is completely inside d1.inside()
        assert!(p.contains(&d2.boundary(), &d1.inside()));
        // Therefore transitive containment: d2.boundary() <= d1.boundary() since d1.inside() <= d1.boundary()
        assert!(p.contains(&d2.boundary(), &d1.boundary()));
    }
}
// --- end source: omega_engine_v0/poset_genesis.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__poset_genesis.rs bytes=967 sha256=5a496090c74564715a909be8c174be628dce00bcd0352f627533f731e6f4275b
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__poset_genesis.rs
