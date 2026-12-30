//! Bounded JSON with duplicate-key rejection. Recovered from symbol_game_runtime/strict_json.rs.
use serde::{
    de::{MapAccess, Visitor},
    Deserialize, Deserializer,
};
use serde_json::{value::RawValue, Map, Number, Value};
use std::{collections::BTreeMap, fmt, str::FromStr};

struct RawObject(BTreeMap<String, Box<RawValue>>);
impl<'de> Deserialize<'de> for RawObject {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct ObjectVisitor;
        impl<'de> Visitor<'de> for ObjectVisitor {
            type Value = RawObject;
            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a JSON object")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut output = BTreeMap::new();
                while let Some(key) = map.next_key::<String>()? {
                    if output.contains_key(&key) {
                        return Err(serde::de::Error::custom(format!(
                            "duplicate JSON key: {key}"
                        )));
                    }
                    output.insert(key, map.next_value::<Box<RawValue>>()?);
                }
                Ok(RawObject(output))
            }
        }
        deserializer.deserialize_map(ObjectVisitor)
    }
}

fn json_error(error: serde_json::Error) -> String {
    let message = error.to_string();
    if message.starts_with("duplicate JSON key: ") {
        message
            .rsplit_once(" at line ")
            .map_or(message.clone(), |(message, _)| message.into())
    } else {
        message
    }
}

fn value(raw: &str) -> Result<Value, String> {
    match raw.as_bytes().first() {
        Some(b'{') => {
            let object: RawObject = serde_json::from_str(raw).map_err(json_error)?;
            let mut output = Map::new();
            for (key, raw_value) in object.0 {
                output.insert(key, value(raw_value.get())?);
            }
            Ok(Value::Object(output))
        }
        Some(b'[') => {
            let array: Vec<Box<RawValue>> = serde_json::from_str(raw).map_err(json_error)?;
            array
                .into_iter()
                .map(|raw| value(raw.get()))
                .collect::<Result<Vec<_>, _>>()
                .map(Value::Array)
        }
        Some(b'"') => serde_json::from_str::<String>(raw)
            .map(Value::String)
            .map_err(json_error),
        Some(b'n') => Ok(Value::Null),
        Some(b't') => Ok(Value::Bool(true)),
        Some(b'f') => Ok(Value::Bool(false)),
        _ => Number::from_str(raw).map(Value::Number).map_err(json_error),
    }
}

/// Parse under a caller-owned complete-envelope ceiling. The ordinary parser
/// retains its 4 MiB ceiling; larger actions must opt in with their own bound.
pub fn parse_with_limit(raw: &[u8], max_bytes: usize) -> Result<Value, String> {
    if raw.len() > max_bytes {
        return Err(format!("JSON input exceeds {max_bytes} bytes"));
    }
    if raw.starts_with(b"\xef\xbb\xbf") {
        return Err(
            "Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)".into(),
        );
    }
    // RawValue validates syntax/depth first; the recursive walk never reinterprets
    // an object with serde_json's private arbitrary-precision number key.
    let root: Box<RawValue> = serde_json::from_slice(raw).map_err(json_error)?;
    value(root.get())
}
