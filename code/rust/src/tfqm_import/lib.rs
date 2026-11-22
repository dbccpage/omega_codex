
pub use tfqm_linear_algebra::linear_algebra;
pub use engine_homology::tfqm as homology;
pub mod qm;
pub use engine_wdp::dag_witnesses;
pub use omega_qed::fqcd;

pub use engine_category_theory as category_theory;
pub use engine_combinatorics as combinatorics;
pub use tfqm_finite_probability as finite_probability;
pub use tfqm_fsp as fsp;
pub use engine_functional as functional;
pub use engine_fusion_categories as fusion_categories;
pub use engine_general_relativity as general_relativity;
pub use engine_higher_category_theory as higher_category_theory;
pub use tfqm_holonomy as holonomy;
pub use engine_homotopy_type_theory as homotopy_type_theory;
pub use engine_lie_theory as lie_theory;
pub use tfqm_local_green_global_red_lggr as local_green_global_red_lggr;
pub use engine_majorana as majorana;
pub use tfqm_mub as mub;
pub use engine_number_theory as number_theory;
pub use engine_operad_theory as operad_theory;
pub use engine_sheaf_theory as sheaf_theory;
pub use tfqm_wdp as wdp;

pub use qm::*;
pub use qm::group_param as group_parameter;

/// The root crate's invariants: those of the fsp crate and of the QM domain module.
pub fn crate_root_inventory_holds() -> Result<(), &'static str> {
    tfqm_fsp::fsp_crate_invariants_hold()?;
    crate::qm::domain::domain_invariants_hold()
}

#[cfg(test)]
mod integration_tests {
    use super::{homology, linear_algebra};

    #[test]
    fn engine_homology_accepts_tfqm_matrices_and_preserves_carrier_serialization() {
        let zero = linear_algebra::ExactMatrix::from_rows(vec![vec![linear_algebra::q(0)]]).unwrap();
        let carrier: homology::Carrier = engine_homology::tfqm::Carrier::new(
            1, 1, 1, zero.clone(), zero, vec![linear_algebra::q(1)],
        ).unwrap();
        let wire = serde_json::to_vec(&carrier).unwrap();
        let decoded: engine_homology::tfqm::Carrier = serde_json::from_slice(&wire).unwrap();
        assert_eq!(decoded, carrier);
    }
}
