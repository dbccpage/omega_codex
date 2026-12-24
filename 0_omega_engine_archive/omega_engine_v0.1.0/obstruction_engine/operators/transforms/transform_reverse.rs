use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct ReverseTransform;

impl TransformOp for ReverseTransform {
    fn name(&self) -> &'static str {
        "transform_reverse"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        Ok(NemotronValue::Text(input.as_str().chars().rev().collect()))
    }
}
