// Contract: Rank Computation — linear/rank.rs
//
// Governs: compute_rank function
// Kind: AlgebraLaw
// Layer: 3 (LinearAlgebra)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct RankAlgebraContract;
impl Sealed for RankAlgebraContract {}
impl AlgebraLawKind for RankAlgebraContract {}

pub fn rank_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_LIN_005".into(),
        name: "MatrixRank".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("DMatrix<f64>".into()),
        codomain_type: Some("usize".into()),
        subject_type: Some("Rank".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "rank_bounds: rank <= min(nrows, ncols)".into(),
            "rank_empty: rank(empty matrix) == 0".into(),
        ]),
        governed_algebra_layer: Some("3_LinearAlgebra".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contract_descriptor_validates() {
        rank_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = rank_contract();
        assert_eq!(desc.id, "ALG_LIN_005");
        assert_eq!(desc.name, "MatrixRank");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 2);
    }
}
