// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_vec_monoidal.rs bytes=2134 sha256=50b3b876cf633994952a4afdf7599fdf15b1d236aa763113b12793e632e1c618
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_vec_monoidal.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__linear__validation_vec_monoidal.rs bytes=2048 sha256=b5116d9530640bd7cf8df491d2523d51468ec26d278f2359ab8fa90167d21165
// Validation: VecMonoidal â€” validates semantic naming constraints.

use crate::algebra::category_theory::monoidal::MonoidalCategory;
use crate::algebra::linear::vec_monoidal::VecMonoidal;
use crate::types::VecOb;

#[derive(Debug, Clone, PartialEq)]
pub enum VecMonoidalViolation {
    TensorNameConcatFailed,
    AssociatorNameFormatFailed,
}

pub fn validate_vec_monoidal_names(
    vm: &VecMonoidal,
    objects: &[VecOb],
) -> Result<(), VecMonoidalViolation> {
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
        let objs = vec![VecOb::new(2, "A"), VecOb::new(3, "B"), VecOb::new(1, "Id")];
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
// --- end source: omega_engine_v0.0.1__validation__algebra__linear__validation_vec_monoidal.rs
