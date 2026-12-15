use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct KoszulSignAlgebraContract;
impl Sealed for KoszulSignAlgebraContract {}
impl AlgebraLawKind for KoszulSignAlgebraContract {}

pub fn koszul_sign_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_008".into(),
        name: "KoszulSign".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("P, P".into()),
        codomain_type: Some("i8".into()),
        subject_type: Some("koszul_sign".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "koszul_symmetry: koszul_sign(a, b) == koszul_sign(b, a)".into(),
            "koszul_odd_odd: koszul_sign(Odd, Odd) == -1".into(),
            "koszul_odd_even: koszul_sign(Odd, Even) == 1".into(),
            "koszul_even_even: koszul_sign(Even, Even) == 1".into(),
            "restricted_range: koszul_sign(a, b) in {-1, 1}".into(),
        ]),
        governed_algebra_layer: Some("1_Scalars".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::scalars::parity::koszul_sign;
    use crate::obstruction_engine::algebra::homological::graded_element::Parity;

    #[test]
    fn contract_descriptor_integrity() {
        let desc = koszul_sign_contract();
        assert_eq!(desc.id, "ALG_SCALAR_008");
        assert_eq!(desc.name, "KoszulSign");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "1_Scalars");
        assert_eq!(desc.subject_type.unwrap(), "koszul_sign");
        assert_eq!(desc.domain_type.unwrap(), "P, P");
        assert_eq!(desc.codomain_type.unwrap(), "i8");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 5);
        assert_eq!(
            laws[0],
            "koszul_symmetry: koszul_sign(a, b) == koszul_sign(b, a)"
        );
        assert_eq!(laws[1], "koszul_odd_odd: koszul_sign(Odd, Odd) == -1");
        assert_eq!(laws[2], "koszul_odd_even: koszul_sign(Odd, Even) == 1");
        assert_eq!(laws[3], "koszul_even_even: koszul_sign(Even, Even) == 1");
        assert_eq!(laws[4], "restricted_range: koszul_sign(a, b) in {-1, 1}");
    }

    #[test]
    fn semantic_law_compliance_koszul_sign() {
        let even = Parity::Even;
        let odd = Parity::Odd;

        assert_eq!(
            koszul_sign(even, odd),
            koszul_sign(odd, even),
            "koszul symmetry failed"
        );
        assert_eq!(koszul_sign(odd, odd), -1, "koszul odd-odd failed");
        assert_eq!(koszul_sign(odd, even), 1, "koszul odd-even failed");
        assert_eq!(koszul_sign(even, even), 1, "koszul even-even failed");

        let all_combinations = [
            koszul_sign(even, even),
            koszul_sign(even, odd),
            koszul_sign(odd, even),
            koszul_sign(odd, odd),
        ];

        for &val in &all_combinations {
            assert!(
                val == 1 || val == -1,
                "restricted range failed: returned {}",
                val
            );
        }
    }
}
