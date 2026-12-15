use one_reading::{
    const_one, const_zero, continue_to_mark, exposed, fieldless_unique, host_check, irrefl_witness,
    nothing_follows, saying_grammar, stay, with_fieldless, Consequence, Fieldless, GrammarItem,
    Reading, Refused, WitnessError, MIN_EXPOSURE, READINGS,
};

#[test]
fn the_public_boundary_matches_the_library_table() {
    assert_eq!(READINGS.len(), 12);
    assert_eq!(
        exposed(Reading::TrivialRelation),
        &[Refused::Relation, Refused::TypeCarrier, Refused::Name]
    );
    assert_eq!(
        exposed(Reading::DirectedOnBool),
        &[
            Refused::Difference,
            Refused::Relation,
            Refused::TypeCarrier,
            Refused::Name
        ]
    );
    for reading in READINGS {
        assert!(exposed(reading).len() >= MIN_EXPOSURE);
    }
    assert_eq!(
        exposed(Reading::NumeralOne),
        &[Refused::Number, Refused::Name]
    );
    assert_eq!(
        saying_grammar(),
        &[GrammarItem::ThereIs, GrammarItem::TheWordOne]
    );
    assert!(fieldless_unique(Fieldless, Fieldless));
    assert_ne!(const_zero(Fieldless), const_one(Fieldless));
    assert_eq!(
        irrefl_witness(true),
        Err(WitnessError::IrreflOnTheOnlyInhabitant)
    );
    assert_ne!(stay(Fieldless), continue_to_mark(Fieldless));
    assert!(!host_check().numeral_selected);
    assert!(with_fieldless().fieldless_carrier_admitted);
    assert!(!with_fieldless().continuation_selected);
    let _refuse: fn(Consequence) -> ! = nothing_follows;
}
