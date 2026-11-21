//! Engine imports for the shared finite probability implementation.
//!
//! Carriers, distributions and kernels have the same types under either package name.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_691bfd89;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_691bfd89<T> = std::result::Result<T, BoundaryError_691bfd89>;
pub use tfqm_finite_probability::{
    classical_instrument, error, finite_set, finite_valuation, joint_table, local_deterministic,
    log_form, majorization, marginal_compatibility, markov_chain, paired_tests, signed_representation,
    simplex, stochastic_map,
};
pub use tfqm_finite_probability::finite_mass::{FiniteMassError, FiniteMassWitness};

#[cfg(test)]
mod test_support;

#[cfg(test)]
mod compatibility_tests {
    use super::{finite_set::FinN, simplex::ProbabilitySimplex};

    #[test]
    fn both_package_names_share_carriers_and_distributions() {
        let carrier: FinN = tfqm_finite_probability::finite_set::FinN::try_new(3).unwrap();
        let law: tfqm_finite_probability::simplex::ProbabilitySimplex =
            ProbabilitySimplex::uniform(&carrier, "three outcomes").unwrap();
        assert_eq!(law.n(), carrier.cardinality());
        assert!(law.is_uniform());
    }
}
