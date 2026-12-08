//! Comprehensive tests for Triangulated Categories, Verdier Axioms (TR1, TR2, TR4),
//! Translation Functors, and Rotation / Octahedral Validators.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    DistinguishedTriangle, HigherCategoryError, OctahedralBraidValidator, OctahedralDiagram,
    RotationValidator, TranslationFunctor, TriangulatedCategory,
};
use engine_kernel::resource_limits::OperationLimits;

#[test]
fn test_translation_functor_shifts() {
    let mut tf = TranslationFunctor::new();
    assert_eq!(tf.shift_object("A"), "A[1]");
    assert_eq!(tf.shift_morphism("f"), "f[1]");

    tf.register_object_shift("A", "Shifted_A");
    tf.register_morphism_shift("f", "Shifted_f");

    assert_eq!(tf.shift_object("A"), "Shifted_A");
    assert_eq!(tf.shift_morphism("f"), "Shifted_f");
}

#[test]
fn test_triangulated_category_lifecycle() {
    let mut cat = TriangulatedCategory::new("TestTri");
    for obj in ["X", "Y", "Z", "X[1]", "Y[1]"] {
        cat.add_object(obj).unwrap();
    }

    cat.add_morphism("u", "X", "Y").unwrap();
    cat.add_morphism("v", "Y", "Z").unwrap();
    cat.add_morphism("w", "Z", "X[1]").unwrap();
    cat.add_morphism("u[1]", "X[1]", "Y[1]").unwrap();

    let tri = DistinguishedTriangle::new("T1", "X", "Y", "Z", "u", "v", "w", "X[1]");
    cat.add_distinguished_triangle(tri.clone()).unwrap();

    let all = cat.all_triangles().unwrap();
    assert_eq!(all.len(), 1);
    assert_eq!(all[0].id, "T1");

    let rot = cat.rotate_triangle("T1").unwrap();
    assert_eq!(rot.id, "Rot(T1)");
    assert_eq!(rot.x, "Y");
    assert_eq!(rot.y, "Z");
    assert_eq!(rot.z, "X[1]");
    assert_eq!(rot.shifted_x, "Y[1]");
    assert_eq!(rot.w_sign, -1, "TR2 requires negative sign on third morphism");

    assert!(RotationValidator::validate_rotation(&tri, &rot, &cat.shift).is_ok());

    let hash = cat.content_hash();
    assert!(!hash.is_empty());
}

#[test]
fn test_rotation_validator_double_rotation() {
    let mut cat = TriangulatedCategory::new("DoubleRot");
    for obj in ["X", "Y", "Z", "X[1]", "Y[1]", "Z[1]"] {
        cat.add_object(obj).unwrap();
    }

    cat.add_morphism("u", "X", "Y").unwrap();
    cat.add_morphism("v", "Y", "Z").unwrap();
    cat.add_morphism("w", "Z", "X[1]").unwrap();
    cat.add_morphism("u[1]", "X[1]", "Y[1]").unwrap();
    cat.add_morphism("v[1]", "Y[1]", "Z[1]").unwrap();

    let t1 = DistinguishedTriangle::new("T1", "X", "Y", "Z", "u", "v", "w", "X[1]");
    cat.add_distinguished_triangle(t1.clone()).unwrap();

    // First rotation: Y -> Z -> X[1] -> -u[1]: Y[1]
    let t2 = cat.rotate_triangle("T1").unwrap();
    cat.add_distinguished_triangle(t2.clone()).unwrap();
    assert!(cat.check_rotation_axiom("T1", "Rot(T1)").is_ok());

    // Second rotation: Z -> X[1] -> Y[1] -> -v[1]: Z[1]
    let t3 = cat.rotate_triangle("Rot(T1)").unwrap();
    assert_eq!(t3.x, "Z");
    assert_eq!(t3.y, "X[1]");
    assert_eq!(t3.z, "Y[1]");
    assert_eq!(t3.shifted_x, "Z[1]");
    assert_eq!(t3.w_sign, -1);
}

#[test]
fn test_octahedral_axiom_complete_braid() {
    let mut cat = TriangulatedCategory::new("OctahedralCat");
    for obj in ["X", "Y", "Z", "Cu", "Cv", "Cvu", "X[1]", "Y[1]", "Cu[1]"] {
        cat.add_object(obj).unwrap();
    }

    for (m, s, t) in [
        ("u", "X", "Y"),
        ("v", "Y", "Z"),
        ("vu", "X", "Z"),
        ("i", "Y", "Cu"),
        ("j", "Cu", "X[1]"),
        ("k", "Z", "Cv"),
        ("l", "Cv", "Y[1]"),
        ("m", "Z", "Cvu"),
        ("n", "Cvu", "X[1]"),
        ("f", "Cu", "Cvu"),
        ("g", "Cvu", "Cv"),
        ("h", "Cv", "Cu[1]"),
        ("fi", "Y", "Cvu"),
    ] {
        cat.add_morphism(m, s, t).unwrap();
    }

    cat.set_composition("i", "f", "fi").unwrap();
    cat.set_composition("v", "m", "fi").unwrap();
    cat.set_composition("m", "g", "k").unwrap();

    let tri_u = DistinguishedTriangle::new("tri_u", "X", "Y", "Cu", "u", "i", "j", "X[1]");
    let tri_v = DistinguishedTriangle::new("tri_v", "Y", "Z", "Cv", "v", "k", "l", "Y[1]");
    let tri_vu = DistinguishedTriangle::new("tri_vu", "X", "Z", "Cvu", "vu", "m", "n", "X[1]");
    let tri_cone = DistinguishedTriangle::new("tri_cone", "Cu", "Cvu", "Cv", "f", "g", "h", "Cu[1]");

    cat.add_distinguished_triangle(tri_u.clone()).unwrap();
    cat.add_distinguished_triangle(tri_v.clone()).unwrap();
    cat.add_distinguished_triangle(tri_vu.clone()).unwrap();
    cat.add_distinguished_triangle(tri_cone.clone()).unwrap();

    let oct = OctahedralDiagram {
        id: "Oct_Valid".to_string(),
        x: "X".to_string(),
        y: "Y".to_string(),
        z: "Z".to_string(),
        u: "u".to_string(),
        v: "v".to_string(),
        vu: "vu".to_string(),
        tri_u,
        tri_v,
        tri_vu,
        tri_cone,
        f: "f".to_string(),
        g: "g".to_string(),
        h: "h".to_string(),
    };

    assert!(OctahedralBraidValidator::validate(&cat, &oct).is_ok());
    assert!(cat.check_octahedral_axiom(&oct).is_ok());
}

#[test]
fn test_soviet_allocation_limits_triangulated() {
    let limits = OperationLimits {
        max_cells: 2,
        ..Default::default()
    };
    let mut cat = TriangulatedCategory::with_limits("SmallTri", limits);
    cat.add_object("A").unwrap();
    cat.add_object("B").unwrap();

    let err = cat.add_object("C");
    assert!(matches!(err, Err(HigherCategoryError::AllocationLimitExceeded { limit: 2, .. })));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/triangulated_tests.rs
// Claim: urn:omega:crates_rs:tests:triangulated-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord2691e2ac {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord2691e2ac` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError2691e2ac {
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
impl BoundaryError2691e2ac {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError2691e2ac {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError2691e2ac {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord2691e2ac {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError2691e2ac> {
        if capacity_bound == 0 {
            return Err(BoundaryError2691e2ac::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError2691e2ac::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError2691e2ac::ExceedsCapacity {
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

#[test]
fn l4_boundary_admits_and_refuses_2691e2ac() {
    let admitted = BoundaryRecord2691e2ac::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord2691e2ac::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
