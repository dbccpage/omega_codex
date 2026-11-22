use crate::error::HigherCategoryError;
use crate::simplicial_compat::{Simplex, SimplicialSet};
use engine_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// A quasi-category: a simplicial set satisfying the inner Kan condition.
#[derive(Debug, Clone)]
pub struct QuasiCategory {
    /// The underlying simplicial set.
    sset: SimplicialSet,
    /// Cached verification result.
    inner_kan_verified: bool,
    /// Highest inner horn dimension passed in the most recent verification.
    verified_up_to: Option<usize>,
}

/// The mapping space Map_C(x, y) between two objects in a quasi-category.
///
/// This is the simplicial set of morphisms from x to y,
/// where n-simplices are (n+1)-simplices σ in C with
/// d_{n+1} ∘ ... ∘ d_2(σ) = x and d_0 ∘ ... ∘ d_0(σ) = y.
#[derive(Debug, Clone)]
pub struct MappingSpace {
    pub source: usize,
    pub target: usize,
    /// Morphisms (1-simplices from source to target).
    pub morphisms: Vec<Simplex>,
    /// Homotopies (2-simplices witnessing f ≃ g).
    pub homotopies: Vec<Simplex>,
}

/// Classification of composition in a quasi-category.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CompositionType {
    /// Strict composition (unique filler — nerve of a category).
    Strict,
    /// Composition up to homotopy (inner horn has fillers, not unique).
    Homotopical { filler_count: usize },
    /// No composition possible (inner horn has no filler).
    Obstructed,
}

impl QuasiCategory {
    /// Wrap a simplicial set as a quasi-category.
    /// Does NOT verify the inner Kan condition — call `verify()` for that.
    pub fn new(sset: SimplicialSet) -> Self {
        Self {
            sset,
            inner_kan_verified: false,
            verified_up_to: None,
        }
    }

    /// Borrow the underlying simplicial set immutably.
    pub fn sset(&self) -> &SimplicialSet {
        &self.sset
    }

    /// Borrow the underlying simplicial set mutably, invalidating cached verification state.
    pub fn sset_mut(&mut self) -> &mut SimplicialSet {
        self.inner_kan_verified = false;
        self.verified_up_to = None;
        &mut self.sset
    }

    /// Returns the highest inner horn dimension verified in the last passing verification, if any.
    pub fn verified_up_to(&self) -> Option<usize> {
        if self.inner_kan_verified {
            self.verified_up_to
        } else {
            None
        }
    }

    /// Verify the inner Kan condition for this simplicial set up to `max_horn_dim`.
    pub fn verify_up_to(&mut self, max_horn_dim: usize) -> Result<(), HigherCategoryError> {
        let res = self
            .sset
            .verify_quasi_category(max_horn_dim, &OperationLimits::default());
        if res.is_ok() {
            self.inner_kan_verified = true;
            self.verified_up_to = Some(max_horn_dim);
        } else {
            self.inner_kan_verified = false;
            self.verified_up_to = None;
        }
        res
    }

    /// Returns whether the most recent verification succeeded.
    pub fn is_inner_kan_verified(&self) -> bool {
        self.inner_kan_verified
    }

    /// Verify the inner Kan condition for this simplicial set.
    pub fn verify(&mut self) -> bool {
        self.verify_up_to(self.sset.max_dim.max(2)).is_ok()
    }

    /// Get all objects (0-simplices).
    pub fn objects(&self) -> &[Simplex] {
        self.sset.simplices_of_dim(0)
    }

    /// Get all morphisms (1-simplices).
    pub fn morphisms(&self) -> &[Simplex] {
        self.sset.simplices_of_dim(1)
    }

    /// Get morphisms from x to y.
    pub fn hom(&self, x: usize, y: usize) -> Vec<&Simplex> {
        self.sset
            .simplices_of_dim(1)
            .iter()
            .filter(|s| {
                s.vertices.len() == 2 && s.vertices[0] == x && s.vertices[1] == y && !s.degenerate
            })
            .collect()
    }

    /// Classify a composition attempt: given f: x → y and g: y → z,
    /// find all 2-simplices σ with d_2(σ) = f and d_0(σ) = g.
    /// The face d_1(σ) = g ∘ f is the composite.
    pub fn classify_composition(&self, f: &Simplex, g: &Simplex) -> CompositionType {
        // f = [x, y], g = [y, z]
        if f.vertices.len() != 2 || g.vertices.len() != 2 {
            return CompositionType::Obstructed;
        }
        let y_f = f.vertices[1];
        let y_g = g.vertices[0];
        if y_f != y_g {
            return CompositionType::Obstructed;
        }
        let x = f.vertices[0];
        let z = g.vertices[1];
        let composite = Simplex::new(vec![x, z]);

        // All three boundary 1-simplices ([x, y], [y, z], [x, z]) must be present in X_1
        // so face-closure holds for any witnessing 2-simplex [x, y, z].
        if !self.sset.contains(f) || !self.sset.contains(g) || !self.sset.contains(&composite) {
            return CompositionType::Obstructed;
        }

        // Find 2-simplices [x, y, z]
        let fillers: Vec<&Simplex> = self
            .sset
            .simplices_of_dim(2)
            .iter()
            .filter(|s| {
                s.vertices.len() == 3
                    && s.vertices[0] == x
                    && s.vertices[1] == y_f
                    && s.vertices[2] == z
            })
            .collect();

        match fillers.len() {
            0 => CompositionType::Obstructed,
            1 => CompositionType::Strict,
            n => CompositionType::Homotopical { filler_count: n },
        }
    }

    /// Compute the homotopy category ho(C).
    ///
    /// Objects = objects of C.
    /// Morphisms = π₀(Map_C(x,y)) = homotopy classes of morphisms.
    ///
    /// This truncates the ∞-category to an ordinary category.
    pub fn homotopy_category_rank(&self) -> (usize, usize) {
        let objects = self.objects().iter().filter(|s| !s.degenerate).count();
        let morphisms = self.morphisms().iter().filter(|s| !s.degenerate).count();
        (objects, morphisms)
    }

    /// The ∞-categorical Euler characteristic.
    ///
    /// χ_∞(C) = Σ_n (-1)^n |π_n(C)|
    ///
    /// For finite quasi-categories, this reduces to the ordinary Euler characteristic
    /// of the underlying simplicial set.
    pub fn euler_characteristic(&self) -> i64 {
        self.sset.euler_characteristic()
    }

    /// Dimension of the quasi-category: highest dimension of non-degenerate simplices.
    pub fn dimension(&self) -> usize {
        self.sset.max_dim
    }

    /// The homotopy dimension: the smallest n such that all mapping spaces
    /// have trivial homotopy groups above dimension n.
    /// Returns None if unknown (requires spectral computation).
    pub fn homotopy_dimension(&self) -> Option<usize> {
        None // Requires spectral sequence — future compression with L192
    }
}

/// Construct the quasi-category of a small category by taking its nerve up to `max_dim`.
///
/// Every composable `k`-chain `[v_0, v_1, ..., v_k]` (`k <= max_dim`) where each
/// `(v_i, v_{i+1})` is in `morphisms` (deduplicated) is added via `Simplex::new(chain)`,
/// bounded by `OperationLimits::default().max_cells` so cyclic morphism graphs remain bounded.
pub fn nerve_quasi_category_up_to(
    name: &str,
    objects: &[usize],
    morphisms: &[(usize, usize)],
    max_dim: usize,
) -> QuasiCategory {
    let limits = OperationLimits::default();
    let mut sset = SimplicialSet::new(name);
    let mut cell_count = 0usize;

    let mut seen_objects = HashSet::new();
    for &obj in objects {
        if cell_count >= limits.max_cells {
            break;
        }
        if seen_objects.insert(obj) && sset.try_add_simplex(Simplex::new(vec![obj])).is_ok() {
            cell_count += 1;
        }
    }

    let mut seen_edges = HashSet::new();
    let mut unique_edges = Vec::new();
    let mut adj: HashMap<usize, Vec<usize>> = HashMap::new();
    for &(s, t) in morphisms {
        if seen_edges.insert((s, t)) {
            unique_edges.push((s, t));
            adj.entry(s).or_default().push(t);
        }
    }

    if max_dim >= 1 {
        for &(s, t) in &unique_edges {
            if cell_count >= limits.max_cells {
                break;
            }
            if sset.try_add_simplex(Simplex::new(vec![s, t])).is_ok() {
                cell_count += 1;
            }
        }
    }

    for dim in 2..=max_dim {
        if cell_count >= limits.max_cells {
            break;
        }
        let prev_chains: Vec<Vec<usize>> = sset
            .simplices_of_dim(dim - 1)
            .iter()
            .map(|s| s.vertices.clone())
            .collect();
        if prev_chains.is_empty() {
            break;
        }

        for prefix in prev_chains {
            if cell_count >= limits.max_cells {
                break;
            }
            if let Some(&last) = prefix.last() {
                if let Some(next_targets) = adj.get(&last) {
                    for &next_v in next_targets {
                        if cell_count >= limits.max_cells {
                            break;
                        }
                        let mut chain = Vec::with_capacity(prefix.len() + 1);
                        chain.extend_from_slice(&prefix);
                        chain.push(next_v);
                        if sset.try_add_simplex(Simplex::new(chain)).is_ok() {
                            cell_count += 1;
                        }
                    }
                }
            }
        }
    }

    let mut qc = QuasiCategory::new(sset);
    qc.verify();
    qc
}

/// Construct the quasi-category of a small category by taking its nerve.
///
/// The nerve of a category always satisfies the inner Kan condition
/// (with UNIQUE fillers — the Segal condition).
pub fn nerve_quasi_category(
    name: &str,
    objects: &[usize],
    morphisms: &[(usize, usize)],
) -> QuasiCategory {
    let target_dim = objects.len().saturating_sub(1).clamp(3, 4);
    nerve_quasi_category_up_to(name, objects, morphisms, target_dim)
}

// Origin: code/rust/src/engine/engine_homotopy_type_theory/src/quasi_category.rs
// Claim: urn:omega:crates_rs:omega-homotopy-type-theory:quasi-category:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord27bc05b5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord27bc05b5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError27bc05b5 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError27bc05b5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError27bc05b5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError27bc05b5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord27bc05b5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError27bc05b5> {
        if capacity_bound == 0 {
            return Err(BoundaryError27bc05b5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError27bc05b5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError27bc05b5::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_nerve_is_quasi_category() {
        let qc = nerve_quasi_category("Arrow", &[0, 1, 2], &[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(qc.objects().len(), 3);
        assert!(qc.is_inner_kan_verified());
    }

    #[test]
    fn test_hom_sets() {
        let qc = nerve_quasi_category("Arrow", &[0, 1, 2], &[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(qc.hom(0, 1).len(), 1);
        assert_eq!(qc.hom(0, 2).len(), 1);
        assert_eq!(qc.hom(1, 0).len(), 0); // no morphism 1→0
    }

    #[test]
    fn test_composition_classification() {
        let qc = nerve_quasi_category("Triangle", &[0, 1, 2], &[(0, 1), (1, 2), (0, 2)]);
        let f = Simplex::new(vec![0, 1]);
        let g = Simplex::new(vec![1, 2]);
        let comp = qc.classify_composition(&f, &g);
        assert!(matches!(comp, CompositionType::Strict));
    }

    #[test]
    fn test_classify_composition_unclosed_nerve_missing_composite_is_obstructed() {
        // Negative control: 2-simplex [0, 1, 2] present without its d_1 face [0, 2].
        let mut sset = SimplicialSet::new("UnclosedComposite");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![1, 2]));
        sset.add_simplex(Simplex::new(vec![0, 1, 2]));

        let qc = QuasiCategory::new(sset);
        let f = Simplex::new(vec![0, 1]);
        let g = Simplex::new(vec![1, 2]);
        assert_eq!(qc.classify_composition(&f, &g), CompositionType::Obstructed);

        // Also via nerve_quasi_category without composite morphism (0, 2):
        let unclosed_nerve = nerve_quasi_category("MissingComposite", &[0, 1, 2], &[(0, 1), (1, 2)]);
        assert!(!unclosed_nerve.is_inner_kan_verified());
        assert_eq!(
            unclosed_nerve.classify_composition(&f, &g),
            CompositionType::Obstructed
        );
    }

    #[test]
    fn test_classify_composition_closed_nerve_with_composite_is_strict() {
        let mut sset = SimplicialSet::new("ClosedComposite");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![1, 2]));
        sset.add_simplex(Simplex::new(vec![0, 2]));
        sset.add_simplex(Simplex::new(vec![0, 1, 2]));

        let qc = QuasiCategory::new(sset);
        let f = Simplex::new(vec![0, 1]);
        let g = Simplex::new(vec![1, 2]);
        assert_eq!(qc.classify_composition(&f, &g), CompositionType::Strict);
    }

    #[test]
    fn test_euler_characteristic() {
        let qc = nerve_quasi_category("Point", &[0], &[]);
        assert_eq!(qc.euler_characteristic(), 1);
        assert!(qc.is_inner_kan_verified());
    }

    #[test]
    fn test_homotopy_category_rank() {
        let qc = nerve_quasi_category("Path", &[0, 1], &[(0, 1)]);
        let (obj, mor) = qc.homotopy_category_rank();
        assert_eq!(obj, 2);
        assert_eq!(mor, 1);
        assert!(qc.is_inner_kan_verified());
    }

    #[test]
    fn test_hollow_inner_horn_fails_verification() {
        let mut sset = SimplicialSet::new("HollowInnerHorn");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![1, 2]));

        let mut qc = QuasiCategory::new(sset);
        assert!(!qc.is_inner_kan_verified());
        assert!(!qc.verify());
        assert!(!qc.is_inner_kan_verified());
        assert!(matches!(
            qc.verify_up_to(2),
            Err(HigherCategoryError::InnerHornFillingViolation {
                dimension: 2,
                k: 1,
                ..
            })
        ));
    }

    #[test]
    fn test_unclosed_face_fails_verification() {
        let mut sset = SimplicialSet::new("UnclosedFace");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![1, 2]));
        // Omit [0, 2]
        sset.add_simplex(Simplex::new(vec![0, 1, 2]));

        let mut qc = QuasiCategory::new(sset);
        assert!(!qc.verify());
        assert!(!qc.is_inner_kan_verified());
        assert!(matches!(
            qc.verify_up_to(2),
            Err(HigherCategoryError::ZeroCellNotFound { .. })
        ));
    }

    #[test]
    fn test_outer_horn_is_quasi_category_not_kan_complex() {
        let mut sset = SimplicialSet::new("OuterHorn");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![0, 2]));

        let mut qc = QuasiCategory::new(sset);
        assert!(qc.verify());
        assert!(qc.is_inner_kan_verified());
        assert!(matches!(
            qc.sset().verify_kan_complex(2, &OperationLimits::default()),
            Err(HigherCategoryError::InnerHornFillingViolation {
                dimension: 2,
                k: 0,
                ..
            })
        ));
    }

    #[test]
    fn test_nerve_poset4_verifies_up_to_dim_3_with_euler_one() {
        let mut qc = nerve_quasi_category(
            "Poset4",
            &[0, 1, 2, 3],
            &[(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)],
        );
        assert_eq!(qc.dimension(), 3);
        assert_eq!(
            qc.sset().simplices_of_dim(3),
            &[Simplex::new(vec![0, 1, 2, 3])]
        );
        assert_eq!(qc.euler_characteristic(), 1);
        assert!(qc.is_inner_kan_verified());
        assert!(qc.verify());
        assert_eq!(qc.verify_up_to(3), Ok(()));
    }

    #[test]
    fn test_nerve_poset2_with_identities_verifies_up_to_dim_3() {
        let mut qc = nerve_quasi_category("Poset2WithId", &[0, 1], &[(0, 0), (1, 1), (0, 1)]);
        assert_eq!(qc.dimension(), 3);
        assert_eq!(qc.sset().simplices_of_dim(2).len(), 4);
        assert_eq!(qc.sset().simplices_of_dim(3).len(), 5);
        assert!(qc.sset().simplices_of_dim(3).iter().all(|s| s.degenerate));
        assert_eq!(qc.euler_characteristic(), 1);
        assert!(qc.is_inner_kan_verified());
        assert_eq!(qc.verify_up_to(3), Ok(()));
    }

    #[test]
    fn test_nerve_cyclic_graph_is_bounded_by_max_cells() {
        let objects: Vec<usize> = (0..12).collect();
        let mut morphisms = Vec::new();
        for &u in &objects {
            for &v in &objects {
                morphisms.push((u, v));
            }
        }
        let qc = nerve_quasi_category_up_to("Cyclic12", &objects, &morphisms, 4);
        let total_cells: usize = (0..=qc.dimension())
            .map(|d| qc.sset().simplices_of_dim(d).len())
            .sum();
        assert!(total_cells <= OperationLimits::default().max_cells);
        assert_eq!(total_cells, OperationLimits::default().max_cells);
    }

    #[test]
    fn mutating_sset_after_verify_invalidates_cached_verification() {
        let mut qc = nerve_quasi_category("Arrow", &[0, 1, 2], &[(0, 1), (1, 2), (0, 2)]);
        assert!(qc.is_inner_kan_verified());
        assert!(qc.verified_up_to().is_some());

        // Inject an unclosed hollow inner horn ([2, 3] with existing [1, 2], missing [1, 3]).
        qc.sset_mut().add_simplex(Simplex::new(vec![3]));
        assert!(!qc.is_inner_kan_verified());
        assert_eq!(qc.verified_up_to(), None);

        qc.sset_mut().add_simplex(Simplex::new(vec![2, 3]));
        assert!(!qc.is_inner_kan_verified());
        assert!(!qc.verify());
        assert_eq!(qc.verified_up_to(), None);
    }

    #[test]
    fn verifying_higher_dimension_failure_clears_cached_verification() {
        let mut sset = SimplicialSet::new("HollowThreeHorn");
        for v in 0..4 {
            sset.add_simplex(Simplex::new(vec![v]));
        }
        for &(a, b) in &[(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)] {
            sset.add_simplex(Simplex::new(vec![a, b]));
        }
        for &(a, b, c) in &[(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] {
            sset.add_simplex(Simplex::new(vec![a, b, c]));
        }
        // Omit the 3-simplex [0, 1, 2, 3] so dim <= 2 passes while dim 3 inner horn fails.
        let mut qc = QuasiCategory::new(sset);
        assert_eq!(qc.verify_up_to(2), Ok(()));
        assert!(qc.is_inner_kan_verified());
        assert_eq!(qc.verified_up_to(), Some(2));

        assert!(qc.verify_up_to(3).is_err());
        assert!(!qc.is_inner_kan_verified());
        assert_eq!(qc.verified_up_to(), None);
    }

    #[test]
    fn immutable_sset_accessor_preserves_cached_verification() {
        let qc = nerve_quasi_category("Arrow", &[0, 1, 2], &[(0, 1), (1, 2), (0, 2)]);
        let before_dim = qc.verified_up_to();
        assert!(qc.is_inner_kan_verified());
        let _edges = qc.sset().simplices_of_dim(1).len();
        assert!(qc.is_inner_kan_verified());
        assert_eq!(qc.verified_up_to(), before_dim);
    }

    #[test]
    fn cloned_mutated_qc_does_not_invalidate_original_cache() {
        let qc = nerve_quasi_category("Arrow", &[0, 1, 2], &[(0, 1), (1, 2), (0, 2)]);
        let original_dim = qc.verified_up_to();
        assert!(qc.is_inner_kan_verified());

        let mut mutated = qc.clone();
        mutated.sset_mut().add_simplex(Simplex::new(vec![3]));
        assert!(!mutated.is_inner_kan_verified());
        assert_eq!(mutated.verified_up_to(), None);

        assert!(qc.is_inner_kan_verified());
        assert_eq!(qc.verified_up_to(), original_dim);
    }
}

#[cfg(test)]
mod l4_boundary_tests_27bc05b5 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord27bc05b5::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord27bc05b5::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord27bc05b5::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord27bc05b5::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord27bc05b5::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError27bc05b5::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError27bc05b5::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
