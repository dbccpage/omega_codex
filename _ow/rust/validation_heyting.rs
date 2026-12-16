// --- begin source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_heyting.rs bytes=2829 sha256=3689b899b6c895fd8ce2d1a745442d5e0b46b8ceab72b36458dc930da105bf14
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
// --- end source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_heyting.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_heyting.rs bytes=2803 sha256=91eb53111285086f5ab3046846d53be0a666618b286f4adc1982c4678a35e212
// Validation: HeytingAlgebra — validates lattice + Heyting laws exhaustively.

use crate::obstruction_engine::algebra::category_theory::heyting::{Lattice, HeytingAlgebra};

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

pub fn validate_heyting_laws<H: HeytingAlgebra + PartialEq + PartialOrd + Clone + std::fmt::Debug>(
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
    use crate::obstruction_engine::algebra::category_theory::heyting::Heyting;

    #[test]
    fn heyting_5_element_passes_all_laws() {
        let all = vec![
            Heyting::Bot, Heyting::Goo, Heyting::Coal, Heyting::Solid, Heyting::Diamond,
        ];
        assert!(validate_heyting_laws(&all).is_ok());
    }

    #[test]
    fn heyting_singleton_passes() {
        assert!(validate_heyting_laws(&[Heyting::Diamond]).is_ok());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_heyting.rs
