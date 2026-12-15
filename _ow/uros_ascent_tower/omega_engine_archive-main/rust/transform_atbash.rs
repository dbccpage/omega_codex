use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::operators::transforms::TransformOp;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone)]
pub struct AtbashTransform;

impl TransformOp for AtbashTransform {
    fn name(&self) -> &'static str {
        "transform_atbash"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure> {
        let mut result = String::with_capacity(input.as_str().len());

        for c in input.as_str().chars() {
            if c.is_ascii_uppercase() {
                let base = b'A';
                result.push((base + 25 - (c as u8 - base)) as char);
            } else if c.is_ascii_lowercase() {
                let base = b'a';
                result.push((base + 25 - (c as u8 - base)) as char);
            } else {
                result.push(c);
            }
        }

        Ok(NemotronValue::Text(result))
    }
}
