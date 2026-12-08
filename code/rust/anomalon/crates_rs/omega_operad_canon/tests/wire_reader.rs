use omega_operad_canon::OperadColour;
use serde::de::{value::StrDeserializer, IntoDeserializer};
use serde::Deserialize;

#[test]
fn registered_colour_typed_and_serde_readers_agree() {
    let typed = OperadColour::from_name("Audit").unwrap();
    let wire: StrDeserializer<'_, serde::de::value::Error> = "Audit".into_deserializer();
    let decoded = OperadColour::deserialize(wire).unwrap();
    assert_eq!(typed, OperadColour::Audit);
    assert_eq!(decoded, typed);
    assert_eq!(decoded.as_str(), "Audit");
    assert_eq!(OperadColour::NAMES.len(), 10);
}

#[test]
fn both_colour_readers_refuse_an_undeclared_name() {
    assert_eq!(OperadColour::from_name("w03_foreign_colour"), None);
    let wire: StrDeserializer<'_, serde::de::value::Error> =
        "w03_foreign_colour".into_deserializer();
    let error = OperadColour::deserialize(wire).unwrap_err().to_string();
    assert!(error.starts_with("unknown variant `w03_foreign_colour`"));
}
