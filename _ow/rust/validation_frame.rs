// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_frame.rs bytes=1534 sha256=402116ae620854cb9c92e8c2dcfec9268493ad407de42c7b87335b661ea15ba3
// Validation: Frame — validates Frame distributivity law.

use crate::obstruction_engine::algebra::category_theory::frame::Frame;
use crate::obstruction_engine::algebra::category_theory::heyting::HeytingAlgebra;

#[derive(Debug, Clone, PartialEq)]
pub enum FrameViolation {
    EmptyJoinNotBot,
    SingletonJoinFailed,
    MeetDistributesFailed,
}

pub fn validate_frame_laws<F: Frame + PartialEq + Clone + std::fmt::Debug>(
    elements: &[F],
) -> Result<(), FrameViolation> {
    (F::arbitrary_join(&[]) == F::bot())
        .then_some(())
        .ok_or(FrameViolation::EmptyJoinNotBot)?;

    elements.iter().try_for_each(|a| {
        (F::arbitrary_join(&[a.clone()]) == *a)
            .then_some(())
            .ok_or(FrameViolation::SingletonJoinFailed)
    })?;

    elements.iter().try_for_each(|a| {
        a.check_meet_distributes_over_join(elements)
            .then_some(())
            .ok_or(FrameViolation::MeetDistributesFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::category_theory::heyting::Heyting;

    #[test]
    fn heyting_frame_passes_all_laws() {
        let all = vec![
            Heyting::Bot, Heyting::Goo, Heyting::Coal, Heyting::Solid, Heyting::Diamond,
        ];
        assert!(validate_frame_laws(&all).is_ok());
    }

    #[test]
    fn frame_empty_set() {
        let empty: Vec<Heyting> = vec![];
        assert!(validate_frame_laws(&empty).is_ok());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_frame.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_frame.rs bytes=1531 sha256=fbe4798bbc3d6a799449dc60adbbaf2bbd58c1d683d33571920b9c4c9a342bc1
// Validation: Frame â€” validates Frame distributivity law.

use crate::algebra::category_theory::frame::Frame;
use crate::algebra::category_theory::heyting::HeytingAlgebra;

#[derive(Debug, Clone, PartialEq)]
pub enum FrameViolation {
    EmptyJoinNotBot,
    SingletonJoinFailed,
    MeetDistributesFailed,
}

pub fn validate_frame_laws<F: Frame + PartialEq + Clone + std::fmt::Debug>(
    elements: &[F],
) -> Result<(), FrameViolation> {
    (F::arbitrary_join(&[]) == F::bot())
        .then_some(())
        .ok_or(FrameViolation::EmptyJoinNotBot)?;

    elements.iter().try_for_each(|a| {
        (F::arbitrary_join(&[a.clone()]) == *a)
            .then_some(())
            .ok_or(FrameViolation::SingletonJoinFailed)
    })?;

    elements.iter().try_for_each(|a| {
        a.check_meet_distributes_over_join(elements)
            .then_some(())
            .ok_or(FrameViolation::MeetDistributesFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::category_theory::heyting::Heyting;

    #[test]
    fn heyting_frame_passes_all_laws() {
        let all = vec![
            Heyting::Bot,
            Heyting::Goo,
            Heyting::Coal,
            Heyting::Solid,
            Heyting::Diamond,
        ];
        assert!(validate_frame_laws(&all).is_ok());
    }

    #[test]
    fn frame_empty_set() {
        let empty: Vec<Heyting> = vec![];
        assert!(validate_frame_laws(&empty).is_ok());
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_frame.rs
