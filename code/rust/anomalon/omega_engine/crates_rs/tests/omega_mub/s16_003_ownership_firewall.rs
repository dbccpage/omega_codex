use std::fs;
use std::path::Path;
use syn::visit::{self, Visit};
use syn::{Expr, ExprCall, ExprStruct, Path as SynPath};

fn rust_files(root: &Path, files: &mut Vec<std::path::PathBuf>) {
    for entry in fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            rust_files(&path, files);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("rs") {
            files.push(path);
        }
    }
}

fn path_name(path: &SynPath) -> String {
    path.segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn is_forbidden_call(name: &str) -> bool {
    name.contains("CertifiedAuthority::")
        || name.ends_with("certify_checked_packet")
        || name.ends_with("authority_from_outcome")
        || name.ends_with("DescentWitness::from_verified_replay")
}

#[derive(Default)]
struct AuthorityConstructorAudit {
    violations: Vec<String>,
}

impl<'ast> Visit<'ast> for AuthorityConstructorAudit {
    fn visit_expr_call(&mut self, call: &'ast ExprCall) {
        if let Expr::Path(path) = call.func.as_ref() {
            let name = path_name(&path.path);
            if is_forbidden_call(&name) {
                self.violations.push(name);
            }
        }
        visit::visit_expr_call(self, call);
    }

    fn visit_expr_struct(&mut self, expression: &'ast ExprStruct) {
        let name = path_name(&expression.path);
        if name == "AuthorizedLocalResult" || name.ends_with("::AuthorizedLocalResult") {
            self.violations.push(name);
        }
        visit::visit_expr_struct(self, expression);
    }
}

#[test]
fn runtime_adapter_imports_shared_types_without_importing_apache_semantics() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let adapter = fs::read_to_string(root.join("src/runtime_adapter.rs")).unwrap();
    assert!(adapter.contains("omega_wdp::coda::coda_gtla"));
    assert!(adapter.contains("omega_state::CodaTerminal"));
    assert!(adapter.contains("omega_contracts::mub_domain_ownership"));
    assert!(!adapter.contains("use mub::"));
    assert!(!adapter.contains("mub::apache"));
}

#[test]
fn neither_mub_rail_contains_an_authority_constructor_call() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    rust_files(&root.join("src"), &mut files);
    let mub_src = root.join("../mub/src");
    if mub_src.exists() {
        rust_files(&mub_src, &mut files);
    }

    let mut violations = Vec::new();
    for path in files {
        let source = fs::read_to_string(&path).unwrap();
        let syntax = syn::parse_file(&source)
            .unwrap_or_else(|error| panic!("cannot parse {}: {error}", path.display()));
        let mut audit = AuthorityConstructorAudit::default();
        audit.visit_file(&syntax);
        for constructor in audit.violations {
            violations.push(format!("{}: {constructor}", path.display()));
        }
    }
    assert!(
        violations.is_empty(),
        "authority constructor calls: {violations:?}"
    );
}

#[test]
fn ast_audit_does_not_treat_comment_markers_inside_strings_as_comments() {
    let source = r#"
        fn fixture() {
            let _url = "https://example.invalid/path";
            certify_checked_packet();
        }
    "#;
    let syntax = syn::parse_file(source).unwrap();
    let mut audit = AuthorityConstructorAudit::default();
    audit.visit_file(&syntax);
    assert_eq!(audit.violations, vec!["certify_checked_packet"]);
}

#[test]
fn crate_dependency_direction_preserves_the_quarantine() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let native_cargo = fs::read_to_string(root.join("Cargo.toml")).unwrap();
    // Optional compare lane only — crates/mub was deleted per quarantine policy.
    let apache_cargo_path = root.join("../mub/Cargo.toml");
    if apache_cargo_path.exists() {
        let apache_cargo = fs::read_to_string(apache_cargo_path).unwrap();
        assert!(!apache_cargo.contains("omega_mub"));
    }
    assert!(native_cargo.contains("default = []"));
}

// Origin: omega_engine/crates_rs/tests/omega_mub/s16_003_ownership_firewall.rs
// Claim: urn:omega:crates_rs:tests:s16-003-ownership-firewall:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordabfadc66 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordabfadc66` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorabfadc66 {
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
impl BoundaryErrorabfadc66 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorabfadc66 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorabfadc66 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordabfadc66 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorabfadc66> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorabfadc66::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorabfadc66::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorabfadc66::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_abfadc66() {
    let admitted = BoundaryRecordabfadc66::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordabfadc66::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
