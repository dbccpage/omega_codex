use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::transform_helpers::caesar_shift;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct CaesarReverseTransform {
    pub shift: i32,
}

impl TransformOp for CaesarReverseTransform {
    fn name(&self) -> &'static str {
        "transform_caesar_reverse"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let shifted = caesar_shift(input.as_str(), self.shift);
        Ok(NemotronValue::Text(shifted.chars().rev().collect()))
    }
}
