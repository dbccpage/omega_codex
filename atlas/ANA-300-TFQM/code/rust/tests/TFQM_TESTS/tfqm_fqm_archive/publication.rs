//! Run the version 0.55.0 publication sources with the Engine crates in this checkout.
extern crate engine_functional as omega_functional;
extern crate engine_number_theory as omega_number_theory;
extern crate engine_quantum_physics as omega_quantum_physics;
extern crate self as finite_qm_native;

#[path = "../../../../atlas/archive/finite_quantum_mechanics/native/src/campaigns/residual_density_calculus.rs"]
pub mod residual_density_calculus;
use residual_density_calculus as residual_density;

// The archived test expects the programme adapter under its original crate name.
// Compile the migrated adapter against the archived ledger type.
#[path = "../../sciences/physics/quantum_physics/verification/campaigns/sector_conditioning.rs"]
pub mod sector_conditioning;
pub mod campaigns {
    pub use super::{residual_density_calculus, sector_conditioning};
}

#[path = "../../../../atlas/archive/finite_quantum_mechanics/native/src/derivation_dag_witnesses.rs"]
mod publication_witnesses;
#[path = "../../../../atlas/archive/finite_quantum_mechanics/native/tests/measurement_conditioning.rs"]
mod measurement_conditioning;
#[path = "../../../../atlas/archive/finite_quantum_mechanics/native/tests/residual_density_boundary.rs"]
mod residual_density_boundary;

#[test]
fn publication_families_remain_identifiable_in_the_engine_receipt() {
    use engine_quantum_physics::derivation_dag_witnesses as engine;
    use std::collections::BTreeMap;

    let publication = publication_witnesses::build_derivation_dag_master_witness_receipt();
    let current = engine::build_derivation_dag_master_witness_receipt();
    assert!(publication.all_passed && current.all_passed);
    let by_id: BTreeMap<_, _> = current.families.iter().map(|row| (&row.family_id, row)).collect();
    assert_eq!(by_id.len(), current.families.len());
    assert_eq!(publication.families.len(), 31);
    for row in publication.families {
        let matching = by_id[&row.family_id];
        assert_eq!(row.covered_nodes, matching.covered_nodes, "{}", row.family_id);
        assert_eq!(row.exact_invariants, matching.exact_invariants, "{}", row.family_id);
        assert_eq!(row.passed, matching.passed);
    }
}
