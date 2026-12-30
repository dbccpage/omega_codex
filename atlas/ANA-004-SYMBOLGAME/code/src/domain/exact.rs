//! Exact rationals. The only wire form is the reduced decimal string
//! (`"0"`, `"-3"`, `"3/4"`). JSON numbers are never accepted.

use num_bigint::BigInt;
use num_rational::BigRational;
use schemars::JsonSchema;
use serde::{de::Error as _, Deserialize, Deserializer, Serialize, Serializer};
use std::str::FromStr;

/// Longest accepted rational literal.
pub const MAX_RATIONAL_CHARS: usize = 96;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Rat(pub BigRational);

impl Rat {
    pub fn zero() -> Self {
        Rat(BigRational::from_integer(BigInt::from(0)))
    }

    /// Accepts only the canonical spelling, so one value has one byte form.
    pub fn parse(text: &str) -> Result<Self, String> {
        if text.is_empty() || text.len() > MAX_RATIONAL_CHARS {
            return Err(format!("rational literal must be 1..={MAX_RATIONAL_CHARS} characters"));
        }
        let (num, den) = text.split_once('/').unwrap_or((text, "1"));
        let bad = || format!("not a rational literal: {text:?}");
        let num = BigInt::from_str(num).map_err(|_| bad())?;
        let den = BigInt::from_str(den).map_err(|_| bad())?;
        if den <= BigInt::from(0) {
            return Err(format!("denominator must be positive: {text:?}"));
        }
        let value = Rat(BigRational::new(num, den));
        if value.to_string() != text {
            return Err(format!("rational {text:?} is not canonical; write {:?}", value.to_string()));
        }
        Ok(value)
    }
}

impl std::fmt::Display for Rat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl Serialize for Rat {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Rat {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Rat::parse(&String::deserialize(d)?).map_err(D::Error::custom)
    }
}

impl JsonSchema for Rat {
    fn schema_name() -> String {
        "Rat".into()
    }
    fn json_schema(_: &mut schemars::gen::SchemaGenerator) -> schemars::schema::Schema {
        let mut schema = schemars::schema::SchemaObject {
            instance_type: Some(schemars::schema::InstanceType::String.into()),
            ..Default::default()
        };
        schema.string().pattern = Some("^(0|-?[1-9][0-9]*(/[1-9][0-9]*)?)$".into());
        schema.string().max_length = Some(MAX_RATIONAL_CHARS as u32);
        schema.into()
    }
}
