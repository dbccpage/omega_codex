use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::transform_helpers::roman_value;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct RomanToIntTransform;

impl TransformOp for RomanToIntTransform {
    fn name(&self) -> &'static str {
        "transform_roman_to_int"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let mut sum = 0i64;
        let mut prev = 0i64;

        for c in input.as_str().chars().rev() {
            let v = roman_value(c)?;
            if v < prev {
                sum -= v;
            } else {
                sum += v;
            }
            prev = v;
        }

        Ok(NemotronValue::Text(sum.to_string()))
    }
}
