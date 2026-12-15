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
