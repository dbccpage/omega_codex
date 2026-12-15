use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::transform_helpers::parse_bit8;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct RotateLeftTransform {
    pub shift: u32,
}

impl TransformOp for RotateLeftTransform {
    fn name(&self) -> &'static str {
        "transform_rotate_left"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let val = parse_bit8(input.as_str())?;
        Ok(NemotronValue::Text(format!("{:08b}", val.rotate_left(self.shift))))
    }
}
