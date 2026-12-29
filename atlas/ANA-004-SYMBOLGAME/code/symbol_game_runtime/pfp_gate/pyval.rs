//! Python value trees for the PFP fail-closed gate. AuthorityEffect: None.
//!
//! The Python adapter sends each value as a tagged node so that dict order,
//! tuple/list identity, exact float ratios and Python `repr` text survive the
//! sorted-key transport. Nodes taken from an input keep their path, so an
//! extracted answer can be handed back as a reference to the caller's object.

use num_bigint::BigInt;
use serde_json::{json, Map, Value};
use std::str::FromStr;

/// Python number for an `int` node: exact, with an optional subclass repr.
#[derive(Debug, Clone)]
pub struct PyInt {
    pub value: BigInt,
    pub repr: Option<String>,
}

#[derive(Debug, Clone)]
pub enum Kind {
    None,
    Bool(bool),
    Int(PyInt),
    /// `ratio` is `float.as_integer_ratio()`; absent for nan and infinities.
    Float {
        repr: String,
        ratio: Option<(BigInt, BigInt)>,
    },
    Str {
        value: String,
        repr: Option<String>,
    },
    List(Vec<PyVal>),
    Tuple(Vec<PyVal>),
    Dict(Vec<(PyVal, PyVal)>),
    Other {
        name: String,
        repr: String,
    },
}

/// Where an input node sits: the named root and the index path below it.
pub type Origin = (String, Vec<usize>);

#[derive(Debug, Clone)]
pub struct PyVal {
    pub kind: Kind,
    pub type_name: String,
    pub origin: Option<Origin>,
}

fn node_err(detail: &str) -> String {
    format!("PFP_GATE_INPUT: {detail}")
}

fn big(text: &str) -> Result<BigInt, String> {
    BigInt::from_str(text).map_err(|_| node_err("integer text is not canonical"))
}

impl PyVal {
    pub fn new(kind: Kind) -> Self {
        let type_name = match &kind {
            Kind::None => "NoneType",
            Kind::Bool(_) => "bool",
            Kind::Int(_) => "int",
            Kind::Float { .. } => "float",
            Kind::Str { .. } => "str",
            Kind::List(_) => "list",
            Kind::Tuple(_) => "tuple",
            Kind::Dict(_) => "dict",
            Kind::Other { name, .. } => name.as_str(),
        }
        .to_owned();
        Self {
            kind,
            type_name,
            origin: None,
        }
    }

    pub fn none() -> Self {
        Self::new(Kind::None)
    }

    pub fn str(value: &str) -> Self {
        Self::new(Kind::Str {
            value: value.to_owned(),
            repr: None,
        })
    }

    pub fn int(value: i64) -> Self {
        Self::new(Kind::Int(PyInt {
            value: BigInt::from(value),
            repr: None,
        }))
    }

    pub fn boolean(value: bool) -> Self {
        Self::new(Kind::Bool(value))
    }

    pub fn dict(items: Vec<(&str, PyVal)>) -> Self {
        Self::new(Kind::Dict(
            items
                .into_iter()
                .map(|(key, value)| (PyVal::str(key), value))
                .collect(),
        ))
    }

    pub fn list(items: Vec<PyVal>) -> Self {
        Self::new(Kind::List(items))
    }

    /// Decode a tagged node; `root` names the input it came from.
    pub fn decode(value: &Value, root: &str) -> Result<Self, String> {
        Self::decode_at(value, root, &mut Vec::new(), 0)
    }

    fn decode_at(
        value: &Value,
        root: &str,
        path: &mut Vec<usize>,
        depth: usize,
    ) -> Result<Self, String> {
        if depth > 256 {
            return Err(node_err("value nesting is too deep"));
        }
        let map = value
            .as_object()
            .ok_or_else(|| node_err("node must be an object"))?;
        let tag = map
            .get("t")
            .and_then(Value::as_str)
            .ok_or_else(|| node_err("node tag must be a string"))?;
        let text = |key: &str| -> Result<String, String> {
            map.get(key)
                .and_then(Value::as_str)
                .map(str::to_owned)
                .ok_or_else(|| node_err(&format!("{tag} node needs string field {key}")))
        };
        let opt_text = |key: &str| map.get(key).and_then(Value::as_str).map(str::to_owned);
        let children = |key: &str| -> Result<&Vec<Value>, String> {
            map.get(key)
                .and_then(Value::as_array)
                .ok_or_else(|| node_err(&format!("{tag} node needs array field {key}")))
        };
        let kind = match tag {
            "none" => Kind::None,
            "bool" => Kind::Bool(
                map.get("v")
                    .and_then(Value::as_bool)
                    .ok_or_else(|| node_err("bool node needs a boolean"))?,
            ),
            "int" => Kind::Int(PyInt {
                value: big(&text("v")?)?,
                repr: opt_text("r"),
            }),
            "float" => {
                let ratio = match (opt_text("n"), opt_text("d")) {
                    (Some(n), Some(d)) => Some((big(&n)?, big(&d)?)),
                    (None, None) => None,
                    _ => return Err(node_err("float ratio needs both n and d")),
                };
                Kind::Float {
                    repr: text("r")?,
                    ratio,
                }
            }
            "str" => Kind::Str {
                value: text("v")?,
                repr: opt_text("r"),
            },
            "list" | "tuple" => {
                let mut items = Vec::new();
                for (index, child) in children("v")?.iter().enumerate() {
                    path.push(index);
                    items.push(Self::decode_at(child, root, path, depth + 1)?);
                    path.pop();
                }
                if tag == "list" {
                    Kind::List(items)
                } else {
                    Kind::Tuple(items)
                }
            }
            "dict" => {
                let mut items = Vec::new();
                for (index, pair) in children("v")?.iter().enumerate() {
                    let pair = pair
                        .as_array()
                        .filter(|pair| pair.len() == 2)
                        .ok_or_else(|| node_err("dict item must be a [key, value] pair"))?;
                    let key = Self::decode_at(&pair[0], root, &mut Vec::new(), depth + 1)?;
                    path.push(index);
                    let item = Self::decode_at(&pair[1], root, path, depth + 1)?;
                    path.pop();
                    items.push((key.detached(), item));
                }
                Kind::Dict(items)
            }
            "other" => Kind::Other {
                name: text("name")?,
                repr: text("r")?,
            },
            _ => return Err(node_err(&format!("unknown node tag {tag}"))),
        };
        let mut node = Self::new(kind);
        if let Some(name) = opt_text("name") {
            node.type_name = name;
        }
        node.origin = Some((root.to_owned(), path.clone()));
        Ok(node)
    }

    fn detached(mut self) -> Self {
        self.origin = None;
        self
    }

    /// Encode for the answer: input nodes become references, built nodes are tagged.
    pub fn encode(&self) -> Value {
        if let Some((root, path)) = &self.origin {
            return json!({"t": "ref", "root": root, "path": path});
        }
        let mut node = Map::new();
        let tag = match &self.kind {
            Kind::None => "none",
            Kind::Bool(value) => {
                node.insert("v".into(), json!(value));
                "bool"
            }
            Kind::Int(int) => {
                node.insert("v".into(), json!(int.value.to_string()));
                "int"
            }
            Kind::Float { repr, .. } => {
                node.insert("r".into(), json!(repr));
                "float"
            }
            Kind::Str { value, .. } => {
                node.insert("v".into(), json!(value));
                "str"
            }
            Kind::List(items) | Kind::Tuple(items) => {
                node.insert("v".into(), items.iter().map(PyVal::encode).collect());
                if matches!(self.kind, Kind::List(_)) {
                    "list"
                } else {
                    "tuple"
                }
            }
            Kind::Dict(items) => {
                let pairs: Vec<Value> = items
                    .iter()
                    .map(|(key, value)| json!([key.encode(), value.encode()]))
                    .collect();
                node.insert("v".into(), Value::Array(pairs));
                "dict"
            }
            Kind::Other { .. } => "none",
        };
        node.insert("t".into(), json!(tag));
        Value::Object(node)
    }

    pub fn is_none(&self) -> bool {
        matches!(self.kind, Kind::None)
    }

    pub fn is_true(&self) -> bool {
        matches!(self.kind, Kind::Bool(true))
    }

    pub fn is_false(&self) -> bool {
        matches!(self.kind, Kind::Bool(false))
    }

    /// `isinstance(x, int) and not isinstance(x, bool)`.
    pub fn as_int(&self) -> Option<&BigInt> {
        match &self.kind {
            Kind::Int(int) => Some(&int.value),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match &self.kind {
            Kind::Str { value, .. } => Some(value),
            _ => None,
        }
    }

    pub fn as_dict(&self) -> Option<&[(PyVal, PyVal)]> {
        match &self.kind {
            Kind::Dict(items) => Some(items),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[PyVal]> {
        match &self.kind {
            Kind::List(items) => Some(items),
            _ => None,
        }
    }

    /// `key in d` for a string key.
    pub fn has(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    /// `d.get(key)` for a string key; `None` when absent or not a dict.
    pub fn get(&self, key: &str) -> Option<&PyVal> {
        self.as_dict()?
            .iter()
            .find(|(item_key, _)| item_key.as_str() == Some(key))
            .map(|(_, value)| value)
    }

    /// Python truthiness.
    pub fn truthy(&self) -> bool {
        match &self.kind {
            Kind::None => false,
            Kind::Bool(value) => *value,
            Kind::Int(int) => int.value != BigInt::from(0),
            Kind::Float { ratio, .. } => ratio
                .as_ref()
                .map_or(true, |(numerator, _)| *numerator != BigInt::from(0)),
            Kind::Str { value, .. } => !value.is_empty(),
            Kind::List(items) | Kind::Tuple(items) => !items.is_empty(),
            Kind::Dict(items) => !items.is_empty(),
            Kind::Other { .. } => true,
        }
    }

    /// Numeric value as an exact ratio, for bool, int and finite float.
    fn ratio(&self) -> Option<(BigInt, BigInt)> {
        match &self.kind {
            Kind::Bool(value) => Some((BigInt::from(i32::from(*value)), BigInt::from(1))),
            Kind::Int(int) => Some((int.value.clone(), BigInt::from(1))),
            Kind::Float { ratio, .. } => ratio.clone(),
            _ => None,
        }
    }

    /// Python `==` over these value kinds.
    pub fn py_eq(&self, other: &PyVal) -> bool {
        let numeric = |value: &PyVal| {
            matches!(
                value.kind,
                Kind::Bool(_) | Kind::Int(_) | Kind::Float { .. }
            )
        };
        if numeric(self) && numeric(other) {
            return match (self.ratio(), other.ratio()) {
                (Some(left), Some(right)) => left == right,
                // Infinities compare by repr; nan never equals anything.
                _ => match (&self.kind, &other.kind) {
                    (
                        Kind::Float {
                            repr: left,
                            ratio: None,
                        },
                        Kind::Float {
                            repr: right,
                            ratio: None,
                        },
                    ) => left == right && left != "nan",
                    _ => false,
                },
            };
        }
        match (&self.kind, &other.kind) {
            (Kind::None, Kind::None) => true,
            (Kind::Str { value: left, .. }, Kind::Str { value: right, .. }) => left == right,
            (Kind::List(left), Kind::List(right)) | (Kind::Tuple(left), Kind::Tuple(right)) => {
                left.len() == right.len() && left.iter().zip(right).all(|(a, b)| a.py_eq(b))
            }
            (Kind::Dict(left), Kind::Dict(right)) => {
                left.len() == right.len()
                    && left.iter().all(|(key, value)| {
                        right
                            .iter()
                            .find(|(other_key, _)| other_key.py_eq(key))
                            .is_some_and(|(_, other_value)| other_value.py_eq(value))
                    })
            }
            (
                Kind::Other {
                    name: left,
                    repr: left_repr,
                },
                Kind::Other {
                    name: right,
                    repr: right_repr,
                },
            ) => left == right && left_repr == right_repr,
            _ => false,
        }
    }

    /// Python `repr`.
    pub fn py_repr(&self) -> String {
        match &self.kind {
            Kind::None => "None".into(),
            Kind::Bool(true) => "True".into(),
            Kind::Bool(false) => "False".into(),
            Kind::Int(int) => int.repr.clone().unwrap_or_else(|| int.value.to_string()),
            Kind::Float { repr, .. } => repr.clone(),
            Kind::Str { value, repr } => repr.clone().unwrap_or_else(|| str_repr(value)),
            Kind::List(items) => format!("[{}]", join_repr(items)),
            Kind::Tuple(items) if items.len() == 1 => format!("({},)", items[0].py_repr()),
            Kind::Tuple(items) => format!("({})", join_repr(items)),
            Kind::Dict(items) => format!(
                "{{{}}}",
                items
                    .iter()
                    .map(|(key, value)| format!("{}: {}", key.py_repr(), value.py_repr()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Kind::Other { repr, .. } => repr.clone(),
        }
    }

    /// Python `str`, as used by f-strings.
    pub fn py_str(&self) -> String {
        match &self.kind {
            Kind::Str { value, .. } => value.clone(),
            Kind::Int(int) => int.value.to_string(),
            _ => self.py_repr(),
        }
    }
}

fn join_repr(items: &[PyVal]) -> String {
    items
        .iter()
        .map(PyVal::py_repr)
        .collect::<Vec<_>>()
        .join(", ")
}

/// Python `repr` of a built string; input strings carry Python's own repr.
pub fn str_repr(value: &str) -> String {
    let quote = if value.contains('\'') && !value.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(value.len() + 2);
    out.push(quote);
    for ch in value.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if printable(c) => out.push(c),
            c => {
                let code = c as u32;
                if code <= 0xff {
                    out.push_str(&format!("\\x{code:02x}"));
                } else if code <= 0xffff {
                    out.push_str(&format!("\\u{code:04x}"));
                } else {
                    out.push_str(&format!("\\U{code:08x}"));
                }
            }
        }
    }
    out.push(quote);
    out
}

/// `str.isprintable` for one character, from the categories Python escapes.
fn printable(c: char) -> bool {
    let code = c as u32;
    if c == ' ' {
        return true;
    }
    if c.is_control() {
        return false;
    }
    let separators = [0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000];
    let format = [0xad, 0x61c, 0x6dd, 0x70f, 0x180e, 0xfeff, 0x110bd];
    !(separators.contains(&code)
        || format.contains(&code)
        || (0x2000..=0x200f).contains(&code)
        || (0x202a..=0x202e).contains(&code)
        || (0x2060..=0x206f).contains(&code)
        || (0x600..=0x605).contains(&code)
        || (0xfff9..=0xfffb).contains(&code)
        || (0x1d173..=0x1d17a).contains(&code)
        || (0xe0000..=0xe007f).contains(&code)
        || (0xe000..=0xf8ff).contains(&code)
        || (0xf0000..=0x10ffff).contains(&code))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(text: &str) -> PyVal {
        PyVal::str(text)
    }

    #[test]
    fn repr_matches_python_for_common_values() {
        assert_eq!(str_repr("it's"), "\"it's\"");
        assert_eq!(str_repr("a'b\"c"), "'a\\'b\"c'");
        assert_eq!(str_repr("tab\there\n"), "'tab\\there\\n'");
        assert_eq!(str_repr("\u{7f}\u{a0}é"), "'\\x7f\\xa0é'");
        let value = PyVal::dict(vec![("x", PyVal::int(1)), ("y", PyVal::list(vec![s("a")]))]);
        assert_eq!(value.py_repr(), "{'x': 1, 'y': ['a']}");
        let tuple = PyVal::new(Kind::Tuple(vec![PyVal::int(1)]));
        assert_eq!(tuple.py_repr(), "(1,)");
    }

    #[test]
    fn equality_follows_python_numeric_tower() {
        let one_float = PyVal::new(Kind::Float {
            repr: "1.0".into(),
            ratio: Some((BigInt::from(1), BigInt::from(1))),
        });
        assert!(PyVal::int(1).py_eq(&PyVal::boolean(true)));
        assert!(PyVal::int(1).py_eq(&one_float));
        assert!(!PyVal::int(1).py_eq(&s("1")));
        let nan = PyVal::new(Kind::Float {
            repr: "nan".into(),
            ratio: None,
        });
        assert!(!nan.py_eq(&nan));
        let left = PyVal::dict(vec![("a", PyVal::int(1)), ("b", PyVal::int(2))]);
        let right = PyVal::dict(vec![("b", PyVal::int(2)), ("a", PyVal::boolean(true))]);
        assert!(left.py_eq(&right));
        let list = PyVal::list(vec![PyVal::int(1)]);
        let tuple = PyVal::new(Kind::Tuple(vec![PyVal::int(1)]));
        assert!(!list.py_eq(&tuple));
    }

    #[test]
    fn decoded_nodes_remember_their_path() {
        let node = serde_json::json!({"t": "dict", "v": [[{"t": "str", "v": "answer"}, {"t": "int", "v": "3"}]]});
        let value = PyVal::decode(&node, "payload").unwrap();
        let answer = value.get("answer").unwrap();
        assert_eq!(
            answer.encode(),
            serde_json::json!({"t": "ref", "root": "payload", "path": [0]})
        );
        assert!(PyVal::decode(&serde_json::json!({"t": "int", "v": "x"}), "payload").is_err());
    }
}
