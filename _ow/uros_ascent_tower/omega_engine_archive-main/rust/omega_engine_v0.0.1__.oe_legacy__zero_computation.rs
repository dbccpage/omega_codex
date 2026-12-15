
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormalTheory {
    SpencerBrown,
    H1Cohomology,
    SecondLaw,
    IrreversibilityOfObservation,
}

#[derive(Debug)]
pub struct CoreIntuition {
    pub statement: &'static str,

    pub formal_witnesses: &'static [FormalTheory],
}

#[derive(Debug)]
pub enum ZeroComputation {
    Core(&'static CoreIntuition),
}

pub const THE_CORE: CoreIntuition = CoreIntuition {
    statement: "You cannot undo looking",
    formal_witnesses: &[
        FormalTheory::SpencerBrown,
        FormalTheory::H1Cohomology,
        FormalTheory::SecondLaw,
        FormalTheory::IrreversibilityOfObservation,
    ],
};

impl ZeroComputation {
    pub fn interpret_witness(&self, theory: &FormalTheory) -> &'static str {
        match theory {
            FormalTheory::SpencerBrown => "The mark cannot be unmarked (only re-marked).",
            FormalTheory::H1Cohomology => {
                "A cohomological hole cannot be filled by continuous deformation. H^1 != 0."
            }
            FormalTheory::SecondLaw => "Entropy strictly increases upon distinction.",
            FormalTheory::IrreversibilityOfObservation => {
                "Observation physically constitutes the state."
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_core_irreducibility() {
        let core = ZeroComputation::Core(&THE_CORE);

        match core {
            ZeroComputation::Core(c) => {
                assert_eq!(c.statement, "You cannot undo looking");
                assert_eq!(c.formal_witnesses.len(), 4);
                assert!(c.formal_witnesses.contains(&FormalTheory::H1Cohomology));
            }
        }
    }

    #[test]
    fn test_witness_interpretation() {
        let core = ZeroComputation::Core(&THE_CORE);
        let statement = core.interpret_witness(&FormalTheory::H1Cohomology);
        assert!(statement.contains("H^1 != 0"));
    }

    #[test]
    fn test_all_formal_witnesses_have_interpretations() {
        let core = ZeroComputation::Core(&THE_CORE);
        {
            let mut __iter = (THE_CORE.formal_witnesses).into_iter();
            loop {
                match __iter.next() {
                    Some(theory) => {
                        let interp = core.interpret_witness(theory);
                        assert!(
                            !interp.is_empty(),
                            "Each theory should have a non-empty interpretation"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_spencer_brown_interpretation() {
        let core = ZeroComputation::Core(&THE_CORE);
        let s = core.interpret_witness(&FormalTheory::SpencerBrown);
        assert!(
            s.contains("mark"),
            "Spencer Brown interpretation should reference 'mark'"
        );
    }

    #[test]
    fn test_second_law_interpretation() {
        let core = ZeroComputation::Core(&THE_CORE);
        let s = core.interpret_witness(&FormalTheory::SecondLaw);
        assert!(s.contains("Entropy"), "Second law should reference entropy");
    }

    #[test]
    fn test_irreversibility_interpretation() {
        let core = ZeroComputation::Core(&THE_CORE);
        let s = core.interpret_witness(&FormalTheory::IrreversibilityOfObservation);
        assert!(s.contains("Observation"), "Should reference observation");
    }

    #[test]
    fn test_formal_theory_equality() {
        assert_eq!(FormalTheory::SpencerBrown, FormalTheory::SpencerBrown);
        assert_ne!(FormalTheory::SpencerBrown, FormalTheory::SecondLaw);
    }
}
