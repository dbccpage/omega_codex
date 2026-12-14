//! Host check for a fixed list of encodings of the saying "There is simply One."
//!
//! The enums are labels in this crate. They are not the saying. A fieldless
//! value compares equal to itself and does not select the numeral 1 or a next
//! step. `Consequence` has no constructor.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Container,
    Space,
    Time,
    Distance,
    Dimension,
    Metric,
    Object,
    Name,
    Number,
    Set,
    TypeCarrier,
    Category,
    Observer,
    Witness,
    Participant,
    Inside,
    Outside,
    Here,
    There,
    Before,
    After,
    Now,
    Identity,
    Difference,
    Relation,
    Us,
    You,
    I,
    Singleton,
    Totality,
    Substance,
    State,
    UnityOfParts,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reading {
    FieldlessCarrier,
    EmptyCarrier,
    NumeralOne,
    Singleton,
    Terminal,
    Totality,
    Substance,
    State,
    UnityOfParts,
    AlephMark,
    TrivialRelation,
    DirectedOnBool,
}

pub const READINGS: [Reading; 12] = [
    Reading::FieldlessCarrier,
    Reading::EmptyCarrier,
    Reading::NumeralOne,
    Reading::Singleton,
    Reading::Terminal,
    Reading::Totality,
    Reading::Substance,
    Reading::State,
    Reading::UnityOfParts,
    Reading::AlephMark,
    Reading::TrivialRelation,
    Reading::DirectedOnBool,
];

pub const MIN_EXPOSURE: usize = 2;

pub fn exposed(reading: Reading) -> &'static [Refused] {
    match reading {
        Reading::FieldlessCarrier => &[
            Refused::TypeCarrier,
            Refused::Name,
            Refused::Object,
            Refused::Identity,
        ],
        Reading::EmptyCarrier => &[Refused::TypeCarrier, Refused::Name, Refused::Container],
        Reading::NumeralOne => &[Refused::Number, Refused::Name],
        Reading::Singleton => &[
            Refused::Set,
            Refused::Singleton,
            Refused::Object,
            Refused::Identity,
        ],
        Reading::Terminal => &[Refused::Category, Refused::Object, Refused::Identity],
        Reading::Totality => &[Refused::Totality, Refused::Object],
        Reading::Substance => &[Refused::Substance, Refused::Object],
        Reading::State => &[Refused::State, Refused::Object],
        Reading::UnityOfParts => &[Refused::UnityOfParts, Refused::Object, Refused::Relation],
        Reading::AlephMark => &[
            Refused::TypeCarrier,
            Refused::Name,
            Refused::Object,
            Refused::Identity,
        ],
        Reading::TrivialRelation => &[Refused::Relation, Refused::TypeCarrier, Refused::Name],
        Reading::DirectedOnBool => &[
            Refused::Difference,
            Refused::Relation,
            Refused::TypeCarrier,
            Refused::Name,
        ],
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrammarItem {
    ThereIs,
    TheWordOne,
}

pub fn saying_grammar() -> &'static [GrammarItem] {
    &[GrammarItem::ThereIs, GrammarItem::TheWordOne]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fieldless;

pub fn fieldless_unique(left: Fieldless, right: Fieldless) -> bool {
    left == right
}

pub fn const_zero(_: Fieldless) -> u8 {
    0
}

pub fn const_one(_: Fieldless) -> u8 {
    1
}

pub fn report_true(_: Fieldless) -> bool {
    true
}

pub fn report_false(_: Fieldless) -> bool {
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    Stay,
    ContinueToMark,
}

pub fn stay(_: Fieldless) -> Next {
    Next::Stay
}

pub fn continue_to_mark(_: Fieldless) -> Next {
    Next::ContinueToMark
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessError {
    IrreflOnTheOnlyInhabitant,
}

pub fn irrefl_witness(holds_of_the_pair: bool) -> Result<(), WitnessError> {
    let left = Fieldless;
    let right = Fieldless;
    if fieldless_unique(left, right) && holds_of_the_pair {
        Err(WitnessError::IrreflOnTheOnlyInhabitant)
    } else {
        Ok(())
    }
}

pub enum Consequence {}

pub fn nothing_follows(item: Consequence) -> ! {
    match item {}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entered {
    pub host_type_theory: bool,
    pub host_equality: bool,
    pub host_names: bool,
    pub fieldless_carrier_admitted: bool,
    pub numeral_selected: bool,
    pub continuation_selected: bool,
}

pub fn host_check() -> Entered {
    Entered {
        host_type_theory: true,
        host_equality: true,
        host_names: true,
        fieldless_carrier_admitted: false,
        numeral_selected: false,
        continuation_selected: false,
    }
}

pub fn with_fieldless() -> Entered {
    Entered {
        fieldless_carrier_admitted: true,
        ..host_check()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_reading_meets_the_minimum_and_two_attain_it() {
        for reading in READINGS {
            assert!(exposed(reading).len() >= MIN_EXPOSURE);
        }
        assert_eq!(exposed(Reading::NumeralOne), &[Refused::Number, Refused::Name]);
        assert_eq!(exposed(Reading::Totality).len(), MIN_EXPOSURE);
        assert_eq!(exposed(Reading::NumeralOne).len(), MIN_EXPOSURE);
        assert_eq!(
            exposed(Reading::FieldlessCarrier),
            exposed(Reading::AlephMark)
        );
    }

    #[test]
    fn saying_grammar_is_the_two_words_and_not_an_empty_list() {
        assert_eq!(
            saying_grammar(),
            &[GrammarItem::ThereIs, GrammarItem::TheWordOne]
        );
    }

    #[test]
    fn fieldless_values_agree_and_do_not_select_a_numeral_or_a_report() {
        let left = Fieldless;
        let right = Fieldless;
        assert!(fieldless_unique(left, right));
        assert_eq!(const_zero(left), const_zero(right));
        assert_eq!(const_one(left), const_one(right));
        assert_ne!(const_zero(left), const_one(left));
        assert_ne!(report_true(left), report_false(left));
    }

    #[test]
    fn an_irreflexive_pair_is_rejected_and_a_non_pair_is_not_a_witness() {
        assert_eq!(
            irrefl_witness(true),
            Err(WitnessError::IrreflOnTheOnlyInhabitant)
        );
        assert_eq!(irrefl_witness(false), Ok(()));
    }

    #[test]
    fn continuation_is_a_separate_choice() {
        let value = Fieldless;
        assert_ne!(stay(value), continue_to_mark(value));
    }

    #[test]
    fn the_ledger_does_not_select_the_numeral_or_the_mark() {
        let check = host_check();
        assert!(!check.numeral_selected);
        assert!(!check.continuation_selected);
        assert!(!check.fieldless_carrier_admitted);
        let admitted = with_fieldless();
        assert!(admitted.fieldless_carrier_admitted);
        assert!(!admitted.numeral_selected);
        assert!(!admitted.continuation_selected);
    }

    #[test]
    fn consequence_has_no_constructor_to_call() {
        let _refuse: fn(Consequence) -> ! = nothing_follows;
    }
}
