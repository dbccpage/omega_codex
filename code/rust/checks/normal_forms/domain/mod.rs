//! Normal forms domain layer: relational dependency algebra, tower forms,
//! topology, fermion-sign forms, reconciliation, ASRF, and contract models.
//!
//! Ports `normal_forms/domain/__init__.py` and the domain modules it exposes
//! (`bqnf_validator.py`, `bqnf_fsign.py` and `fixture_ports.py` are ported
//! elsewhere), plus `normal_forms/tower/` under [`tower`]. The public names
//! below follow the Python names.

pub mod asrf;
pub mod contract_validation;
pub mod contracts;
pub mod error;
pub mod examples;
pub mod nf_domain_index;
pub mod pyfmt;
pub mod quantum_forms;
pub mod reconciliation;
pub mod relational;
pub mod relational_advanced;
pub mod relational_extensions;
pub mod scalar;
pub mod topology;
pub mod tower;
pub mod tower_forms;

pub use contracts::{
    NFClassification, NFIdentity, NFPurpose, NormalFormContract, NormalFormVerificationReceipt, ProofObligation,
};
pub use error::{DomainError, DomainResult, ErrorKind};
pub use examples::{
    order_line, order_line_fails_second_normal_form, street_journal_title,
    street_journal_title_passes_third_and_fails_boyce_codd, street_journal_title_split,
};
pub use nf_domain_index::{is_tbnf_token_string, NfDomainIndex, NfFamily, NfIndexEntry};
pub use relational::{
    attr_set, chase_join_dependency, check_1nf, check_2nf, check_3nf, check_5nf, check_5nf_with_budget,
    check_6nf, check_6nf_with_theory, check_bcnf, check_dependency_preservation, check_dknf, check_etnf,
    check_lossless_decomposition, check_rfnf, check_sknf, check_sknf_with_theory, compute_attribute_closure,
    compute_minimal_cover, evaluate_join_dependency_on_relation, find_candidate_keys, AttrSet, ChaseOptions,
    ChaseResult, FiveNfDecision, FunctionalDependency, JoinDependency, RelationalSchema, SixNfDecision,
    SixNfTheory, SknfDecision, SknfTheory, Verdict,
};
pub use relational_advanced::{decompose_bcnf_tree, project_functional_dependencies, synthesize_3nf_bernstein};
pub use relational_extensions::{check_4nf, MultivaluedDependency};
pub use scalar::Scalar;
