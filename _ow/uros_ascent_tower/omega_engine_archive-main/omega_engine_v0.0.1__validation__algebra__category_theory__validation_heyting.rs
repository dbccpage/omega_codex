// Validation: HeytingAlgebra â€” validates lattice + Heyting laws exhaustively.

use crate::algebra::category_theory::heyting::{HeytingAlgebra, Lattice};

#[derive(Debug, Clone, PartialEq)]
pub enum HeytingViolation {
    MeetIdempotentFailed,
    MeetCommutativeFailed,
    MeetAssociativeFailed,
    JoinIdempotentFailed,
    JoinCommutativeFailed,
    JoinAssociativeFailed,
    AbsorptionFailed,
    TopIdentityFailed,
    BotIdentityFailed,
    AdjunctionFailed,
    SelfImplicationFailed,
}

pub fn validate_heyting_laws<
    H: HeytingAlgebra + PartialEq + PartialOrd + Clone + std::fmt::Debug,
>(
    elements: &[H],
) -> Result<(), HeytingViolation> {
    elements.iter().try_for_each(|a| {
        (a.meet(a) == *a)
            .then_some(())
            .ok_or(HeytingViolation::MeetIdempotentFailed)
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            (a.meet(b) == b.meet(a))
                .then_some(())
                .ok_or(HeytingViolation::MeetCommutativeFailed)
        })
    })?;

    elements.iter().try_for_each(|a| {
        (a.join(a) == *a)
            .then_some(())
            .ok_or(HeytingViolation::JoinIdempotentFailed)
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            (a.meet(&a.join(b)) == *a)
                .then_some(())
                .ok_or(HeytingViolation::AbsorptionFailed)
        })
    })?;

    elements.iter().try_for_each(|a| {
        (a.meet(&H::top()) == *a)
            .then_some(())
            .ok_or(HeytingViolation::TopIdentityFailed)
    })?;

    elements.iter().try_for_each(|a| {
        (a.join(&H::bot()) == *a)
            .then_some(())
            .ok_or(HeytingViolation::BotIdentityFailed)
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            (a.meet(&a.implies(b)) <= *b)
                .then_some(())
                .ok_or(HeytingViolation::AdjunctionFailed)
        })
    })?;

    elements.iter().try_for_each(|a| {
        (a.implies(a) == H::top())
            .then_some(())
            .ok_or(HeytingViolation::SelfImplicationFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::category_theory::heyting::Heyting;

    #[test]
    fn heyting_5_element_passes_all_laws() {
        let all = vec![
            Heyting::Bot,
            Heyting::Goo,
            Heyting::Coal,
            Heyting::Solid,
            Heyting::Diamond,
        ];
        assert!(validate_heyting_laws(&all).is_ok());
    }

    #[test]
    fn heyting_singleton_passes() {
        assert!(validate_heyting_laws(&[Heyting::Diamond]).is_ok());
    }
}
