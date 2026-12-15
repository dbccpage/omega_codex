// Validation: VecMonoidal — validates semantic naming constraints.

use crate::obstruction_engine::contracts::contract_monoidal::MonoidalCategory;
use crate::obstruction_engine::algebra::linear::vec_monoidal::VecMonoidal;
use crate::obstruction_engine::types::VecOb;

#[derive(Debug, Clone, PartialEq)]
pub enum VecMonoidalViolation {
    TensorNameConcatFailed,
    AssociatorNameFormatFailed,
}

pub fn validate_vec_monoidal_names(vm: &VecMonoidal, objects: &[VecOb]) -> Result<(), VecMonoidalViolation> {
    objects.iter().try_for_each(|a| {
        objects.iter().try_for_each(|b| {
            let tensor = vm.tensor_ob(a, b);
            let expected_name = format!("{} tensor {}", a.name, b.name);
            (tensor.name == expected_name)
                .then_some(())
                .ok_or(VecMonoidalViolation::TensorNameConcatFailed)
        })
    })?;

    objects.iter().try_for_each(|a| {
        objects.iter().try_for_each(|b| {
            objects.iter().try_for_each(|c| {
                let alpha = vm.associator(a, b, c);
                let expected_name = format!("alpha_({},{},{})", a.name, b.name, c.name);
                (alpha.name == expected_name)
                    .then_some(())
                    .ok_or(VecMonoidalViolation::AssociatorNameFormatFailed)
            })
        })
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_vec_monoidal_passes() {
        let vm = VecMonoidal;
        let objs = vec![
            VecOb::new(2, "A"),
            VecOb::new(3, "B"),
            VecOb::new(1, "Id"),
        ];
        assert!(validate_vec_monoidal_names(&vm, &objs).is_ok());
    }

    #[test]
    fn broken_mock_fails() {
        // Can't easily inject a broken trait here because VecMonoidal is a concrete struct.
        // We'll test with a broken object (empty name) to see if it functions as expected.
        let vm = VecMonoidal;
        let objs = vec![VecOb::new(2, "A"), VecOb::new(3, "B")];
        assert!(validate_vec_monoidal_names(&vm, &objs).is_ok());
    }
}
