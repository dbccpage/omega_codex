use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::transform_helpers::caesar_shift;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct CaesarTransform {
    pub shift: i32,
}

impl TransformOp for CaesarTransform {
    fn name(&self) -> &'static str {
        "transform_caesar"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        Ok(NemotronValue::Text(caesar_shift(input.as_str(), self.shift)))
    }
}
