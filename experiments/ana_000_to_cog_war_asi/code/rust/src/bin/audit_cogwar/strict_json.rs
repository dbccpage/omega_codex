use super::Result;
use serde::de::{Deserialize, Deserializer, Error, MapAccess, Visitor};
use serde_json::{value::RawValue, Number, Value};
use std::{collections::BTreeMap, fmt};

struct Object<'a>(BTreeMap<String, &'a RawValue>);

impl<'de> Deserialize<'de> for Object<'de> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        struct UniqueKeys;

        impl<'de> Visitor<'de> for UniqueKeys {
            type Value = Object<'de>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an object with unique keys")
            }

            fn visit_map<A: MapAccess<'de>>(
                self,
                mut input: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut pairs = BTreeMap::new();
                while let Some((key, value)) = input.next_entry::<String, &RawValue>()? {
                    if pairs.contains_key(&key) {
                        return Err(A::Error::custom(format!("duplicate JSON key: {key}")));
                    }
                    pairs.insert(key, value);
                }
                Ok(Object(pairs))
            }
        }

        deserializer.deserialize_map(UniqueKeys)
    }
}

pub fn parse(text: &str) -> Result<Value> {
    let raw: &RawValue = serde_json::from_str(text)?;
    decode(raw, 0)
}

fn decode(raw: &RawValue, depth: usize) -> Result<Value> {
    if depth > 128 {
        return Err("JSON nesting exceeds 128 levels".into());
    }
    let token = raw.get();
    match token.as_bytes()[0] {
        b'{' => {
            let object: Object<'_> = serde_json::from_str(token)?;
            object
                .0
                .into_iter()
                .map(|(key, raw)| Ok((key, decode(raw, depth + 1)?)))
                .collect::<Result<_>>()
                .map(Value::Object)
        }
        b'[' => {
            let entries: Vec<&RawValue> = serde_json::from_str(token)?;
            entries
                .into_iter()
                .map(|raw| decode(raw, depth + 1))
                .collect::<Result<_>>()
                .map(Value::Array)
        }
        b'-' | b'0'..=b'9' => {
            // Canonicalize spelling while keeping JSON integers exact. Floating-point
            // literals share a body if they decode to the same finite binary64 value.
            let number = if token.contains(['.', 'e', 'E']) {
                Number::from_f64(token.parse()?).ok_or("nonfinite JSON number")?
            } else if token == "-0" {
                Number::from(0)
            } else {
                token.parse()?
            };
            Ok(Value::Number(number))
        }
        _ => Ok(serde_json::from_str(token)?),
    }
}
