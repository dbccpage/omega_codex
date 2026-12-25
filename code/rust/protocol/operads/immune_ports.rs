//! Workflow-owned immune records and inward application ports.
//! Host labels describe supplied evidence; admission does not authenticate them.
use crate::Refusal;
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{value::RawValue, Number, Value};
use std::{collections::BTreeSet, str::FromStr};

fn value_error(message: impl Into<String>) -> Refusal {
    Refusal::new("IMMUNE_PORT_VALUE_ERROR", message)
}
fn text(value: &str, label: &str) -> Result<(), Refusal> {
    if value
        .trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
        .is_empty()
    {
        return Err(value_error(format!("{label} must be a non-empty str")));
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExactCount(BigUint);
impl ExactCount {
    pub fn new(value: BigUint) -> Self {
        Self(value)
    }
    pub fn get(&self) -> &BigUint {
        &self.0
    }
}
impl Serialize for ExactCount {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        Number::from_str(&self.0.to_string())
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}
impl<'de> Deserialize<'de> for ExactCount {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let token = Box::<RawValue>::deserialize(deserializer)?;
        let count = BigInt::from_str(token.get())
            .ok()
            .and_then(|value| value.to_biguint());
        count
            .map(Self)
            .ok_or_else(|| serde::de::Error::custom("count must be an exact int >= 0"))
    }
}

fn rational_serialize<S: Serializer>(
    value: &BigRational,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serde_json::json!({"numerator":value.numer().to_string(),"denominator":value.denom().to_string()}).serialize(serializer)
}
fn rational_deserialize<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<BigRational, D::Error> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Wire {
        numerator: String,
        denominator: String,
    }
    let wire = Wire::deserialize(deserializer)?;
    let numerator = BigInt::from_str(&wire.numerator).map_err(serde::de::Error::custom)?;
    let denominator = BigInt::from_str(&wire.denominator).map_err(serde::de::Error::custom)?;
    if denominator.is_zero() {
        return Err(serde::de::Error::custom(
            "fraction denominator must be nonzero",
        ));
    }
    Ok(BigRational::new(numerator, denominator))
}

macro_rules! record {
    ($name:ident { $( $(#[$meta:meta])* $field:ident: $ty:ty ),* $(,)? }) => {
        #[derive(Debug, Clone, PartialEq, Eq, Serialize)]
        pub struct $name { $( $(#[$meta])* $field: $ty ),* }
        impl $name {
            pub fn new($( $field: $ty ),*) -> Result<Self, Refusal> {
                let value = Self { $( $field ),* };
                value.validate()?;
                Ok(value)
            }
            $( pub fn $field(&self) -> &$ty { &self.$field } )*
            pub fn from_bytes(bytes: &[u8]) -> Result<Self, Refusal> {
                serde_json::from_slice(bytes).map_err(|error| Refusal::new("IMMUNE_PORT_WIRE_INVALID",error.to_string()))
            }
            pub fn from_json(value: &Value) -> Result<Self, Refusal> {
                let bytes = serde_json::to_vec(value).map_err(|error| Refusal::new("IMMUNE_PORT_WIRE_INVALID",error.to_string()))?;
                Self::from_bytes(&bytes)
            }
        }
        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                #[derive(Deserialize)]
                #[serde(deny_unknown_fields)]
                struct Wire { $( $(#[$meta])* $field: $ty ),* }
                let wire = Wire::deserialize(deserializer)?;
                Self::new($( wire.$field ),*).map_err(serde::de::Error::custom)
            }
        }
    }
}

record!(DetectorMatch {
    epitope: String,
    matched_text: String,
    offset: ExactCount
});
impl DetectorMatch {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.epitope, "epitope")?;
        text(&self.matched_text, "matched_text")
    }
}
record!(HostDangerObservation {
    kind: String, severity: String, defect_count: ExactCount, evidence_digest: String, observer_id: String,
    #[serde(default)] evidence_spans: Vec<(ExactCount, ExactCount)>,
});
impl HostDangerObservation {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.kind, "kind")?;
        if !["LOW", "MEDIUM", "HIGH", "CRITICAL"].contains(&self.severity.as_str()) {
            return Err(value_error(
                "severity must be one of ['CRITICAL', 'HIGH', 'LOW', 'MEDIUM']",
            ));
        }
        text(&self.evidence_digest, "evidence_digest")?;
        text(&self.observer_id, "observer_id")
    }
}
record!(DetectorIdentity { detector_id: String, predicates: BTreeSet<String>, offsets_are_content: bool });
impl DetectorIdentity {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.detector_id, "detector_id")
    }
}
record!(SensorReading {
    sensor_id: String,
    #[serde(
        serialize_with = "rational_serialize",
        deserialize_with = "rational_deserialize"
    )]
    value: BigRational,
});
impl SensorReading {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.sensor_id, "sensor_id")
    }
}
record!(ImmuneVerdict {
    blocks: bool,
    decision: String,
    rationale: String
});
impl ImmuneVerdict {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.decision, "decision")?;
        text(&self.rationale, "rationale")
    }
}

pub trait ImmuneScreenPort {
    fn danger_verdict(
        &mut self,
        matches: &[DetectorMatch],
        danger: Option<&HostDangerObservation>,
        detector: &DetectorIdentity,
    ) -> Result<ImmuneVerdict, Refusal>;
    fn quorum_verdict(&mut self, readings: &[SensorReading]) -> Result<ImmuneVerdict, Refusal>;
    fn trigger_tolerance_verdict(
        &mut self,
        rule_id: &str,
        phrases: &[String],
    ) -> Result<ImmuneVerdict, Refusal>;
}

// Origin: code/rust/src/protocol/operads/src/immune_ports.rs
// Claim: urn:omega:crates_rs:omega-operads:immune-ports:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
