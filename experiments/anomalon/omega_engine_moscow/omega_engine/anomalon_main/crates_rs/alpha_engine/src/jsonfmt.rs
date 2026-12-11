//! A tiny JSON value + pretty-printer that reproduces CPython's
//! `json.dumps(obj, indent=2, sort_keys=True)` byte-for-byte for the value
//! shapes this crate emits (objects, arrays, ints, bools, ASCII strings).

use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Json {
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<Json>),
    /// Ordered map; iteration is sorted by key, matching `sort_keys=True`.
    Object(BTreeMap<String, Json>),
}

impl Json {
    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    pub fn pair(i: usize, j: usize) -> Json {
        Json::Array(vec![Json::Int(i as i64), Json::Int(j as i64)])
    }

    /// Serialize with two-space indentation and sorted keys, plus the trailing
    /// newline `run.py` appends.
    pub fn to_python_json(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, 0);
        out.push('\n');
        out
    }

    fn write(&self, out: &mut String, level: usize) {
        match self {
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => out.push_str(&n.to_string()),
            Json::Str(s) => write_escaped(out, s),
            Json::Array(items) => {
                if items.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push_str("[\n");
                for (idx, item) in items.iter().enumerate() {
                    push_indent(out, level + 1);
                    item.write(out, level + 1);
                    if idx + 1 < items.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                push_indent(out, level);
                out.push(']');
            }
            Json::Object(map) => {
                if map.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push_str("{\n");
                let entries: Vec<(&String, &Json)> = map.iter().collect();
                for (idx, (key, value)) in entries.iter().enumerate() {
                    push_indent(out, level + 1);
                    write_escaped(out, key);
                    out.push_str(": ");
                    value.write(out, level + 1);
                    if idx + 1 < entries.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                push_indent(out, level);
                out.push('}');
            }
        }
    }
}

fn push_indent(out: &mut String, level: usize) {
    for _ in 0..(level * 2) {
        out.push(' ');
    }
}

fn write_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}
