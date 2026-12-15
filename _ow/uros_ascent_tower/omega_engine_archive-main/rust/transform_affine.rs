use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct AffineTransform {
    pub a: i64,
    pub b: i64,
}

impl TransformOp for AffineTransform {
    fn name(&self) -> &'static str {
        "transform_affine"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let x = input.as_str().parse::<i64>().map_err(|_| TransformFailure::UndefinedTransformation)?;
        Ok(NemotronValue::Text((self.a * x + self.b).to_string()))
    }
}
