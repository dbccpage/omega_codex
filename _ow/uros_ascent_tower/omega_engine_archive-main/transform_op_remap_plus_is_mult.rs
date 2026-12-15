use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct OpRemapPlusIsMultTransform;

impl TransformOp for OpRemapPlusIsMultTransform {
    fn name(&self) -> &'static str {
        "transform_op_remap_plus_is_mult"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let parts: Vec<&str> = input.as_str().split('+').map(str::trim).collect();
        if parts.len() != 2 {
            return Err(TransformFailure::OutsideAdmissibleDomain);
        }

        let a = parts[0].parse::<i64>().map_err(|_| TransformFailure::UndefinedTransformation)?;
        let b = parts[1].parse::<i64>().map_err(|_| TransformFailure::UndefinedTransformation)?;
        Ok(NemotronValue::Text((a * b).to_string()))
    }
}
