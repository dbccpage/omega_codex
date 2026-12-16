use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::transform_helpers::parse_bit8;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;
use crate::obstruction_engine::contracts::base_contracts::kinds::{
    DeclaresContract, DeclaresSubjectKind, TransformKind,
};
use crate::obstruction_engine::validation::contract_shape_validation::require_transform_contract_shape;
use crate::obstruction_engine::contracts::contracts_contract::SubjectKind;
use crate::obstruction_engine::contracts::operators::transforms::contract_xor_mask::XOR_MASK_TRANSFORM_CONTRACT;

#[derive(Debug, Clone)]
pub struct XorMaskTransform {
    pub mask: u8,
}

impl TransformOp for XorMaskTransform {
    fn name(&self) -> &'static str {
        "transform_xor_mask"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let s = input.as_str();
        let val = parse_bit8(s)?;
        Ok(NemotronValue::Text(format!("{:08b}", val ^ self.mask)))
    }
}

impl DeclaresSubjectKind for XorMaskTransform {
    const SUBJECT_KIND: SubjectKind = SubjectKind::Transform;
}

impl TransformKind for XorMaskTransform {}

impl DeclaresContract for XorMaskTransform {
    const CONTRACT: crate::obstruction_engine::contracts::contracts_contract::ContractInstance =
        XOR_MASK_TRANSFORM_CONTRACT;
}

const _: () = {
    require_transform_contract_shape::<XorMaskTransform>();
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_8bit_input() {
        let op = XorMaskTransform { mask: 0b10101010 };
        let input = NemotronValue::Text("11001100".to_string());
        let result = op.apply(&input).unwrap();
        assert_eq!(result.as_str(), "01100110");
        
        let closure_result = op.apply(&result).unwrap();
        assert_eq!(closure_result.as_str(), "11001100");
    }

    #[test]
    fn test_invalid_input_yields_correct_failure() {
        let op = XorMaskTransform { mask: 0b10101010 };
        let input = NemotronValue::Text("1001X0".to_string()); // Not 8 bits, not binary
        
        let result = op.apply(&input);
        assert!(matches!(result, Err(TransformFailure::OutsideAdmissibleDomain)));
    }
    
    #[test]
    fn test_determinism() {
        let op = XorMaskTransform { mask: 0b00001111 };
        let input = NemotronValue::Text("00000000".to_string());
        
        let result1 = op.apply(&input).unwrap();
        let result2 = op.apply(&input).unwrap();
        assert_eq!(result1.as_str(), result2.as_str());
    }
}
