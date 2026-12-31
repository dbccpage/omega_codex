//! Exact rationals. The only wire form is the reduced decimal string
//! (`"0"`, `"-3"`, `"3/4"`). JSON numbers are never accepted.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use schemars::JsonSchema;
use serde::{de::Error as _, Deserialize, Deserializer, Serialize, Serializer};
use std::str::FromStr;

/// Longest accepted rational literal in a move. Problem literals are bounded
/// more tightly in `problem.rs`, so that an optimal move always fits here.
pub const MAX_RATIONAL_CHARS: usize = 8300;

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

/// Whether the values have a common denominator of at most `max_bits` bits. This
/// bounds the cost of adding them; without it, values that are each short enough
/// can still sum to one that is far too long.
pub fn common_denominator_fits(values: &[Rat], max_bits: u64) -> bool {
    let mut common = BigInt::from(1);
    values.iter().all(|v| {
        extend(&mut common, v.0.denom());
        common.bits() <= max_bits
    })
}

/// `gcd(n, d)` for positive `d`. The remainder first: one division is far cheaper
/// than a binary gcd of numbers of very different lengths.
fn gcd(n: &BigInt, d: &BigInt) -> BigInt {
    (n % d).gcd(d)
}

fn extend(common: &mut BigInt, den: &BigInt) {
    *common *= den / gcd(common, den);
}

/// Integers `n` and one `d > 0` with `values[i] = n[i] / d`. Sums over integers
/// need a single reduction at the end instead of one per term.
pub fn scaled<'a>(values: impl Iterator<Item = &'a BigRational> + Clone) -> (Vec<BigInt>, BigInt) {
    let mut common = BigInt::from(1);
    values.clone().for_each(|v| extend(&mut common, v.denom()));
    let ints = values.map(|v| v.numer() * (&common / v.denom())).collect();
    (ints, common)
}

/// `n / (d1 * d2 * ...)` in lowest terms, for positive factors. Removing the
/// common part of one factor at a time costs far less than one gcd with their
/// product, and leaves nothing in common with an earlier factor.
pub fn reduced(mut n: BigInt, factors: &[&BigInt]) -> Rat {
    let mut den = BigInt::from(1);
    for &d in factors {
        let common = gcd(&n, d);
        n /= &common;
        den *= d / common;
    }
    Rat(BigRational::new_raw(n, den))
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
