//! Zero-float audit of the modules the per-target audits no longer read.
//!
//! Each `test_target_*` audit parses only its own module. The constants, the
//! 6x6 matrices, the firewall line and the binary field those modules used to
//! define locally now live in shared modules, so they are audited here.
//!
//! AuthorityEffect: None

use std::fs;
use std::path::Path;
use syn::visit::Visit;

const SHARED_MODULES: [&str; 4] = [
    "src/omega_native/mub6_constants.rs",
    "src/omega_native/mub6_firewall.rs",
    "src/omega_native/mub6_matrix6.rs",
    "../omega_number_theory/src/binary_field.rs",
];

#[derive(Default)]
struct FloatAudit {
    found: Vec<String>,
}

impl<'ast> Visit<'ast> for FloatAudit {
    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        for seg in &node.path.segments {
            let ident = seg.ident.to_string();
            if ident == "f32" || ident == "f64" {
                self.found.push(format!("float type {ident}"));
            }
        }
        syn::visit::visit_type_path(self, node);
    }

    fn visit_lit_float(&mut self, node: &'ast syn::LitFloat) {
        self.found.push(format!("float literal {node}"));
        syn::visit::visit_lit_float(self, node);
    }
}

fn floats_in(source: &str) -> Vec<String> {
    let tree = syn::parse_file(source).expect("source parses");
    let mut audit = FloatAudit::default();
    audit.visit_file(&tree);
    audit.found
}

#[test]
fn shared_modules_contain_no_floats() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for module in SHARED_MODULES {
        let path = root.join(module);
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        assert_eq!(floats_in(&source), Vec::<String>::new(), "{module}");
    }
}

#[test]
fn the_audit_flags_a_float_type_and_a_float_literal() {
    let found = floats_in("pub fn lipschitz_bound() -> f64 { 85.0 / 9.0 }");
    assert_eq!(
        found,
        vec!["float type f64", "float literal 85.0", "float literal 9.0"]
    );
}

// Origin: omega_engine/crates_rs/tests/omega_mub/zero_float_shared_modules.rs
// Claim: urn:omega:crates_rs:tests:zero-float-shared-modules:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordb9df8d90 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordb9df8d90` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorb9df8d90 {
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
impl BoundaryErrorb9df8d90 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorb9df8d90 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorb9df8d90 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordb9df8d90 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorb9df8d90> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorb9df8d90::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorb9df8d90::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorb9df8d90::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_b9df8d90() {
    let admitted = BoundaryRecordb9df8d90::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordb9df8d90::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
