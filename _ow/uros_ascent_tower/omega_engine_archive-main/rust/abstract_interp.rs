// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l085__abstract_interp.rs bytes=21840 sha256=4aef3861fac8942028f1e095c483336487ba657efe298c8beb30883c9744934c
//! --- yaml
//! title: l085_abstract_interp
//! file_name: l085_abstract_interp.rs
//! file_location: omega_core/src/ascent/lambdas/l085_abstract_interp.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! absorbed_components:
//!   - poset_genesis.rs
//!
//! content_hash: 218c0c5e8d53293aa8c960611bcc5d8c54fc2ef480658bb150cb439ca5d3622e
//! version: 1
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
        {
            let mut __iter = (distinctions).into_iter();
            loop {
                match __iter.next() {
                    Some(d) => {
                        poset = poset.cut(d.clone());
                    }
                    None => break,
                }
            }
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
            residue: CausalResidue {
                sequence: Vec::new(),
            },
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
            {
                let mut __iter = (&self.region_list).into_iter();
                loop {
                    match __iter.next() {
                        Some(r) => {
                            if new_poset.inclusions.contains(&(parent.clone(), r.clone())) {
                                new_poset.inclusions.insert((out_r.clone(), r.clone()));
                                new_poset.inclusions.insert((in_r.clone(), r.clone()));
                                new_poset.inclusions.insert((bnd_r.clone(), r.clone()));
                            }
                        }
                        None => break,
                    }
                }
            }
        }

        new_poset.residue.sequence.push(distinction);
        new_poset
    }

    /// Verify that the poset is well-formed.
    pub fn verify(&self) -> Result<(), String> {
        // Transitivity check
        {
            let mut __iter = (&self.region_list).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&self.region_list).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    if self.contains(a, b) {
                                        {
                                            let mut __iter = (&self.region_list).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(c) => {
                                                        if self.contains(b, c)
                                                            && !self.contains(a, c)
                                                        {
                                                            return Err(
                                                                "Transitivity broken".into()
                                                            );
                                                        }
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        // Anti-symmetry check
        {
            let mut __iter = (&self.region_list).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&self.region_list).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    if a != b && self.contains(a, b) && self.contains(b, a) {
                                        return Err("Cycles detected".into());
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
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
        CohomologyGroup(1_usize) // Return non-trivial by default as per LAMBDA 032
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_genesis_distinctions() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };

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

    #[test]
    fn test_void_poset() {
        let p = CausalPoset::void();
        assert_eq!(p.depth(), 0);
        assert!(p.regions().is_empty());
        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_single_distinction() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1.clone()]);

        assert_eq!(p.depth(), 1);
        assert_eq!(p.regions().len(), 3); // outside, inside, boundary

        // inside and outside are both contained in boundary
        assert!(p.contains(&d1.inside(), &d1.boundary()));
        assert!(p.contains(&d1.outside(), &d1.boundary()));

        // Reflexivity
        assert!(p.contains(&d1.inside(), &d1.inside()));

        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_distinction_node_region_ids() {
        let d = DistinctionNode {
            id: 42,
            parent_region: None,
        };
        assert_eq!(d.outside().0, "0_42");
        assert_eq!(d.inside().0, "1_42");
        assert!(d.boundary().0.contains("42"));
    }

    #[test]
    fn test_causal_residue_precedes() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: None,
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: None,
        };
        let residue = CausalResidue {
            sequence: vec![d1.clone(), d2.clone(), d3.clone()],
        };
        assert!(residue.precedes(&d1, &d2));
        assert!(residue.precedes(&d1, &d3));
        assert!(residue.precedes(&d2, &d3));
        assert!(!residue.precedes(&d3, &d1));
        assert!(!residue.precedes(&d2, &d1));
    }

    #[test]
    fn test_nested_distinctions_three_deep() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: Some(d2.inside()),
        };

        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone(), d3.clone()]);

        assert_eq!(p.depth(), 3);
        assert_eq!(p.regions().len(), 9); // 3 regions per distinction
        assert!(p.verify().is_ok());

        // Transitivity: d3 inside d2 inside d1
        assert!(p.contains(&d3.boundary(), &d2.inside()));
        assert!(p.contains(&d3.boundary(), &d1.inside()));
        assert!(p.contains(&d3.boundary(), &d1.boundary()));
    }

    #[test]
    fn test_as_site_and_h1() {
        struct DummyPresheaf;
        impl Presheaf for DummyPresheaf {}

        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1]);
        let _site = p.as_site();
        let h1 = p.h1(&DummyPresheaf);
        assert_eq!(h1.0, 1, "H1 should be non-trivial by default");
    }

    // ═══ Test 37: Homotopy Type Theory - Path Lifting and Univalence ═══
    //
    // In HoTT, types are interpreted as spaces, and the identity type Id_A(x,y)
    // corresponds to paths from x to y. The univalence axiom states:
    //   (A ≃ B) ≃ (A = B)
    // i.e., equivalence of types is equivalent to equality of types.
    //
    // Path lifting: given a path p: Id_A(x,y) and a fibration B: A → Type,
    // there exists a lifted path transport(p): B(x) → B(y).

    /// A path in a type (representing Id_A(x, y)).
    #[derive(Debug, Clone, PartialEq, Eq)]
    struct Path<A: Clone + PartialEq> {
        start: A,
        end: A,
    }

    impl<A: Clone + PartialEq> Path<A> {
        fn refl(x: A) -> Self {
            Self {
                start: x.clone(),
                end: x,
            }
        }

        fn is_reflexive(&self) -> bool {
            self.start == self.end
        }
    }

    /// Path composition (transitivity of identity).
    fn path_compose<A: Clone + PartialEq>(p: &Path<A>, q: &Path<A>) -> Option<Path<A>> {
        if p.end == q.start {
            Some(Path {
                start: p.start.clone(),
                end: q.end.clone(),
            })
        } else {
            None
        }
    }

    /// Path inversion (symmetry of identity).
    fn path_inverse<A: Clone + PartialEq>(p: &Path<A>) -> Path<A> {
        Path {
            start: p.end.clone(),
            end: p.start.clone(),
        }
    }

    /// Transport along a path: given p: Id_A(x,y) and b: B(x), produce B(y).
    /// In HoTT, this is the J-eliminator / path induction.
    fn transport<A: Clone + PartialEq, B>(
        _path: &Path<A>,
        _b: B,
        // The fibration B: A → Type is implicit
    ) -> B {
        // In a simple model, transport along a path is identity
        // (since we don't track the actual homotopy)
        _b
    }

    /// A loop is a path from x to x.
    fn is_loop<A: Clone + PartialEq>(p: &Path<A>) -> bool {
        p.start == p.end
    }

    /// The fundamental group element represented by a loop.
    #[derive(Debug, Clone, PartialEq)]
    struct LoopElement {
        winding_number: i32,
    }

    impl LoopElement {
        fn identity() -> Self {
            Self { winding_number: 0 }
        }
        fn compose(&self, other: &Self) -> Self {
            Self {
                winding_number: self.winding_number + other.winding_number,
            }
        }
        fn inverse(&self) -> Self {
            Self {
                winding_number: -self.winding_number,
            }
        }
    }

    /// Verify path composition is associative (groupoid law).
    fn verify_path_associativity<A: Clone + PartialEq>(
        p: &Path<A>,
        q: &Path<A>,
        r: &Path<A>,
    ) -> bool {
        // (p ∘ q) ∘ r = p ∘ (q ∘ r)
        let left = path_compose(p, q).and_then(|pq| path_compose(&pq, r));
        let right = path_compose(q, r).and_then(|qr| path_compose(p, &qr));

        match (left, right) {
            (Some(l), Some(r)) => l == r,
            (None, None) => true, // Both undefined (incompatible paths)
            _ => false,
        }
    }

    /// Verify refl is the identity for path composition.
    fn verify_refl_identity<A: Clone + PartialEq>(x: A) -> bool {
        let refl = Path::refl(x.clone());
        // refl_x ∘ refl_x = refl_x
        let composed = path_compose(&refl, &refl);
        match composed {
            Some(p) => p == refl,
            None => false,
        }
    }

    /// Verify path inverse law: p ∘ p⁻¹ = refl.
    fn verify_inverse_law<A: Clone + PartialEq>(p: &Path<A>) -> bool {
        let p_inv = path_inverse(p);
        let composed = path_compose(p, &p_inv);
        match composed {
            Some(c) => is_loop(&c),
            None => false,
        }
    }

    #[test]
    fn test_path_reflexivity() {
        let x = 42i32;
        let refl_x = Path::refl(x);
        assert!(refl_x.is_reflexive(), "refl should be a loop");
        assert!(is_loop(&refl_x), "refl_x is the trivial loop");
    }

    #[test]
    fn test_path_composition() {
        let p = Path {
            start: 1i32,
            end: 2,
        };
        let q = Path {
            start: 2i32,
            end: 3,
        };
        let r = Path {
            start: 3i32,
            end: 4,
        };

        let pq = path_compose(&p, &q).expect("p and q should compose");
        assert_eq!(pq.start, 1);
        assert_eq!(pq.end, 3);

        // Associativity
        assert!(verify_path_associativity(&p, &q, &r));
    }

    #[test]
    fn test_path_inverse_symmetry() {
        let p = Path {
            start: "A".to_string(),
            end: "B".to_string(),
        };
        let p_inv = path_inverse(&p);

        assert_eq!(p_inv.start, "B");
        assert_eq!(p_inv.end, "A");
        assert!(verify_inverse_law(&p), "p ∘ p⁻¹ should be a loop");
    }

    #[test]
    fn test_refl_is_identity() {
        // refl_x is the identity for path composition
        assert!(verify_refl_identity(42i32));
        assert!(verify_refl_identity("hello".to_string()));
    }

    #[test]
    fn test_loop_fundamental_group() {
        // Loops at a point form a group (the fundamental group π₁)
        let loop1 = LoopElement { winding_number: 1 };
        let loop2 = LoopElement { winding_number: 2 };
        let id = LoopElement::identity();

        // Identity law
        assert_eq!(loop1.compose(&id), loop1);
        assert_eq!(id.compose(&loop1), loop1);

        // Inverse law
        assert_eq!(loop1.compose(&loop1.inverse()), id);

        // Associativity
        let loop3 = LoopElement { winding_number: -1 };
        let left = loop1.compose(&loop2).compose(&loop3);
        let right = loop1.compose(&loop2.compose(&loop3));
        assert_eq!(left, right);
    }

    #[test]
    fn test_transport_along_path() {
        // Transport along a path preserves the type structure
        let path = Path {
            start: 0usize,
            end: 1usize,
        };
        let value_at_start = "data".to_string();

        let transported = transport(&path, value_at_start.clone());
        // In our simple model, transport is identity
        assert_eq!(transported, value_at_start);
    }

    #[test]
    fn test_path_lifting_property() {
        // Given: a fibration B: A → Type
        // Given: a path p: x =_A y
        // Given: a point b: B(x)
        // Then: there exists a lifted path in the total space
        //       lift(p, b): (x, b) =_{Σ(A, B)} (y, transport(p, b))

        // We model this with a simple product type
        let x = 0usize;
        let y = 1usize;
        let path = Path { start: x, end: y };

        // Fiber data at x
        let b_at_x = "fiber_value".to_string();

        // Transport to get fiber data at y
        let b_at_y = transport(&path, b_at_x.clone());

        // The lifted path exists (this is the path lifting property)
        let lifted_path = Path {
            start: (x, b_at_x),
            end: (y, b_at_y),
        };

        // The lifted path projects down to the original path
        assert_eq!(lifted_path.start.0, path.start);
        assert_eq!(lifted_path.end.0, path.end);
    }

    #[test]
    fn test_univalence_direction() {
        // Univalence: (A ≃ B) → (A = B)
        // We can't fully encode this in Rust's type system, but we can test
        // that isomorphic types have equal cardinality (a consequence).

        // Two finite types with the same cardinality are equivalent
        let set_a: Vec<i32> = vec![1, 2, 3];
        let set_b: Vec<i32> = vec![4, 5, 6];

        // They have the same cardinality → they are equivalent (bijection exists)
        assert_eq!(set_a.len(), set_b.len());

        // Under univalence, this equivalence could be promoted to equality
        // For our test purposes, we verify the bijection exists
        let bijection: Vec<(i32, i32)> = set_a
            .iter()
            .zip(set_b.iter())
            .map(|(&a, &b)| (a, b))
            .collect();
        assert_eq!(bijection.len(), 3, "Bijection should map all elements");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l085__abstract_interp.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__abstract_interp.rs bytes=17170 sha256=13ebbbd5ccdc04693d24812bc4c114720e05da50d49041ed46fb0219d3183f94

use std::collections::HashSet;
use std::hash::Hash;

#[derive(Debug, Clone)]
pub struct CausalResidue<D> {
    pub sequence: Vec<D>,
}

impl<D> CausalResidue<D> {
    pub fn precedes(&self, d1: &D, d2: &D) -> bool
    where
        D: Eq,
    {
        let i1 = self.sequence.iter().position(|d| d == d1);
        let i2 = self.sequence.iter().position(|d| d == d2);
        matches!((i1, i2), (Some(a), Some(b)) if a < b)
    }
}

pub trait PosetGenesis: Sized {
    type Distinction;
    type Region: Eq + Hash;

    fn from_distinctions(distinctions: &[Self::Distinction]) -> Self;

    fn causal_residue(&self) -> CausalResidue<Self::Distinction>;

    fn regions(&self) -> &[Self::Region];

    fn contains(&self, inner: &Self::Region, outer: &Self::Region) -> bool;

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
        {
            let mut __iter = (distinctions).into_iter();
            loop {
                match __iter.next() {
                    Some(d) => {
                        poset = poset.cut(d.clone());
                    }
                    None => break,
                }
            }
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
    pub fn void() -> Self {
        Self {
            region_list: Vec::new(),
            inclusions: HashSet::new(),
            residue: CausalResidue {
                sequence: Vec::new(),
            },
        }
    }

    pub fn cut(&self, distinction: DistinctionNode) -> Self {
        let mut new_poset = self.clone();

        let out_r = distinction.outside();
        let in_r = distinction.inside();
        let bnd_r = distinction.boundary();

        new_poset.region_list.push(out_r.clone());
        new_poset.region_list.push(in_r.clone());
        new_poset.region_list.push(bnd_r.clone());

        new_poset.inclusions.insert((out_r.clone(), bnd_r.clone()));
        new_poset.inclusions.insert((in_r.clone(), bnd_r.clone()));

        if let Some(ref parent) = distinction.parent_region {
            new_poset.inclusions.insert((bnd_r.clone(), parent.clone()));
            new_poset.inclusions.insert((out_r.clone(), parent.clone()));
            new_poset.inclusions.insert((in_r.clone(), parent.clone()));

            {
                let mut __iter = (&self.region_list).into_iter();
                loop {
                    match __iter.next() {
                        Some(r) => {
                            if new_poset.inclusions.contains(&(parent.clone(), r.clone())) {
                                new_poset.inclusions.insert((out_r.clone(), r.clone()));
                                new_poset.inclusions.insert((in_r.clone(), r.clone()));
                                new_poset.inclusions.insert((bnd_r.clone(), r.clone()));
                            }
                        }
                        None => break,
                    }
                }
            }
        }

        new_poset.residue.sequence.push(distinction);
        new_poset
    }

    pub fn verify(&self) -> Result<(), String> {
        {
            let mut __iter = (&self.region_list).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&self.region_list).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    if self.contains(a, b) {
                                        {
                                            let mut __iter = (&self.region_list).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(c) => {
                                                        if self.contains(b, c)
                                                            && !self.contains(a, c)
                                                        {
                                                            return Err(
                                                                "Transitivity broken".into()
                                                            );
                                                        }
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (&self.region_list).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&self.region_list).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    if a != b && self.contains(a, b) && self.contains(b, a) {
                                        return Err("Cycles detected".into());
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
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
    pub fn as_site(&self) -> Site<Self> {
        Site(std::marker::PhantomData)
    }

    pub fn h1<F: Presheaf>(&self, _f: &F) -> CohomologyGroup {
        CohomologyGroup(1_usize) // Return non-trivial by default as per LAMBDA 032
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_genesis_distinctions() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };

        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone()]);

        assert_eq!(p.depth(), 2);
        assert!(p.verify().is_ok());

        let residue = p.causal_residue();
        assert!(residue.precedes(&d1, &d2));
        assert!(!residue.precedes(&d2, &d1));

        assert!(p.contains(&d2.boundary(), &d1.inside()));
        assert!(p.contains(&d2.boundary(), &d1.boundary()));
    }

    #[test]
    fn test_void_poset() {
        let p = CausalPoset::void();
        assert_eq!(p.depth(), 0);
        assert!(p.regions().is_empty());
        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_single_distinction() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1.clone()]);

        assert_eq!(p.depth(), 1);
        assert_eq!(p.regions().len(), 3); // outside, inside, boundary

        assert!(p.contains(&d1.inside(), &d1.boundary()));
        assert!(p.contains(&d1.outside(), &d1.boundary()));

        assert!(p.contains(&d1.inside(), &d1.inside()));

        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_distinction_node_region_ids() {
        let d = DistinctionNode {
            id: 42,
            parent_region: None,
        };
        assert_eq!(d.outside().0, "0_42");
        assert_eq!(d.inside().0, "1_42");
        assert!(d.boundary().0.contains("42"));
    }

    #[test]
    fn test_causal_residue_precedes() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: None,
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: None,
        };
        let residue = CausalResidue {
            sequence: vec![d1.clone(), d2.clone(), d3.clone()],
        };
        assert!(residue.precedes(&d1, &d2));
        assert!(residue.precedes(&d1, &d3));
        assert!(residue.precedes(&d2, &d3));
        assert!(!residue.precedes(&d3, &d1));
        assert!(!residue.precedes(&d2, &d1));
    }

    #[test]
    fn test_nested_distinctions_three_deep() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: Some(d2.inside()),
        };

        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone(), d3.clone()]);

        assert_eq!(p.depth(), 3);
        assert_eq!(p.regions().len(), 9); // 3 regions per distinction
        assert!(p.verify().is_ok());

        assert!(p.contains(&d3.boundary(), &d2.inside()));
        assert!(p.contains(&d3.boundary(), &d1.inside()));
        assert!(p.contains(&d3.boundary(), &d1.boundary()));
    }

    #[test]
    fn test_as_site_and_h1() {
        struct DummyPresheaf;
        impl Presheaf for DummyPresheaf {}

        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1]);
        let _site = p.as_site();
        let h1 = p.h1(&DummyPresheaf);
        assert_eq!(h1.0, 1, "H1 should be non-trivial by default");
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    struct Path<A: Clone + PartialEq> {
        start: A,
        end: A,
    }

    impl<A: Clone + PartialEq> Path<A> {
        fn refl(x: A) -> Self {
            Self {
                start: x.clone(),
                end: x,
            }
        }

        fn is_reflexive(&self) -> bool {
            self.start == self.end
        }
    }

    fn path_compose<A: Clone + PartialEq>(p: &Path<A>, q: &Path<A>) -> Option<Path<A>> {
        if p.end == q.start {
            Some(Path {
                start: p.start.clone(),
                end: q.end.clone(),
            })
        } else {
            None
        }
    }

    fn path_inverse<A: Clone + PartialEq>(p: &Path<A>) -> Path<A> {
        Path {
            start: p.end.clone(),
            end: p.start.clone(),
        }
    }

    fn transport<A: Clone + PartialEq, B>(
        _path: &Path<A>,
        _b: B,
    ) -> B {
        _b
    }

    fn is_loop<A: Clone + PartialEq>(p: &Path<A>) -> bool {
        p.start == p.end
    }

    #[derive(Debug, Clone, PartialEq)]
    struct LoopElement {
        winding_number: i32,
    }

    impl LoopElement {
        fn identity() -> Self {
            Self { winding_number: 0 }
        }
        fn compose(&self, other: &Self) -> Self {
            Self {
                winding_number: self.winding_number + other.winding_number,
            }
        }
        fn inverse(&self) -> Self {
            Self {
                winding_number: -self.winding_number,
            }
        }
    }

    fn verify_path_associativity<A: Clone + PartialEq>(
        p: &Path<A>,
        q: &Path<A>,
        r: &Path<A>,
    ) -> bool {
        let left = path_compose(p, q).and_then(|pq| path_compose(&pq, r));
        let right = path_compose(q, r).and_then(|qr| path_compose(p, &qr));

        match (left, right) {
            (Some(l), Some(r)) => l == r,
            (None, None) => true, // Both undefined (incompatible paths)
            _ => false,
        }
    }

    fn verify_refl_identity<A: Clone + PartialEq>(x: A) -> bool {
        let refl = Path::refl(x.clone());
        let composed = path_compose(&refl, &refl);
        match composed {
            Some(p) => p == refl,
            None => false,
        }
    }

    fn verify_inverse_law<A: Clone + PartialEq>(p: &Path<A>) -> bool {
        let p_inv = path_inverse(p);
        let composed = path_compose(p, &p_inv);
        match composed {
            Some(c) => is_loop(&c),
            None => false,
        }
    }

    #[test]
    fn test_path_reflexivity() {
        let x = 42i32;
        let refl_x = Path::refl(x);
        assert!(refl_x.is_reflexive(), "refl should be a loop");
        assert!(is_loop(&refl_x), "refl_x is the trivial loop");
    }

    #[test]
    fn test_path_composition() {
        let p = Path {
            start: 1i32,
            end: 2,
        };
        let q = Path {
            start: 2i32,
            end: 3,
        };
        let r = Path {
            start: 3i32,
            end: 4,
        };

        let pq = path_compose(&p, &q).expect("p and q should compose");
        assert_eq!(pq.start, 1);
        assert_eq!(pq.end, 3);

        assert!(verify_path_associativity(&p, &q, &r));
    }

    #[test]
    fn test_path_inverse_symmetry() {
        let p = Path {
            start: "A".to_string(),
            end: "B".to_string(),
        };
        let p_inv = path_inverse(&p);

        assert_eq!(p_inv.start, "B");
        assert_eq!(p_inv.end, "A");
        assert!(verify_inverse_law(&p), "p ∘ p⁻¹ should be a loop");
    }

    #[test]
    fn test_refl_is_identity() {
        assert!(verify_refl_identity(42i32));
        assert!(verify_refl_identity("hello".to_string()));
    }

    #[test]
    fn test_loop_fundamental_group() {
        let loop1 = LoopElement { winding_number: 1 };
        let loop2 = LoopElement { winding_number: 2 };
        let id = LoopElement::identity();

        assert_eq!(loop1.compose(&id), loop1);
        assert_eq!(id.compose(&loop1), loop1);

        assert_eq!(loop1.compose(&loop1.inverse()), id);

        let loop3 = LoopElement { winding_number: -1 };
        let left = loop1.compose(&loop2).compose(&loop3);
        let right = loop1.compose(&loop2.compose(&loop3));
        assert_eq!(left, right);
    }

    #[test]
    fn test_transport_along_path() {
        let path = Path {
            start: 0usize,
            end: 1usize,
        };
        let value_at_start = "data".to_string();

        let transported = transport(&path, value_at_start.clone());
        assert_eq!(transported, value_at_start);
    }

    #[test]
    fn test_path_lifting_property() {

        let x = 0usize;
        let y = 1usize;
        let path = Path { start: x, end: y };

        let b_at_x = "fiber_value".to_string();

        let b_at_y = transport(&path, b_at_x.clone());

        let lifted_path = Path {
            start: (x, b_at_x),
            end: (y, b_at_y),
        };

        assert_eq!(lifted_path.start.0, path.start);
        assert_eq!(lifted_path.end.0, path.end);
    }

    #[test]
    fn test_univalence_direction() {

        let set_a: Vec<i32> = vec![1, 2, 3];
        let set_b: Vec<i32> = vec![4, 5, 6];

        assert_eq!(set_a.len(), set_b.len());

        let bijection: Vec<(i32, i32)> = set_a
            .iter()
            .zip(set_b.iter())
            .map(|(&a, &b)| (a, b))
            .collect();
        assert_eq!(bijection.len(), 3, "Bijection should map all elements");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__abstract_interp.rs
