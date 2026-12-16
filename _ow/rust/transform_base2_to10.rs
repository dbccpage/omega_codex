use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct Base2To10Transform;

impl TransformOp for Base2To10Transform {
    fn name(&self) -> &'static str {
        "transform_base2_to10"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let s = input.as_str();
        if !s.chars().all(|c| c == '0' || c == '1') {
            return Err(TransformFailure::OutsideAdmissibleDomain);
        }
        let v = u64::from_str_radix(s, 2).map_err(|_| TransformFailure::UndefinedTransformation)?;
        Ok(NemotronValue::Text(v.to_string()))
    }
}
