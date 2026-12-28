use crate::{
    types::{Kind, Ty},
    Meter, Problem, Result, MAX_BYTES, MAX_DEPTH, MAX_NODES, MAX_ROWS,
};
use serde::{
    de::{self, MapAccess, SeqAccess, Visitor},
    Deserialize, Deserializer,
};
use serde_json::Value as Json;
use std::{cmp::Ordering, collections::BTreeMap, fmt, rc::Rc};

pub(crate) type Val = Rc<Value>;
#[derive(Debug)]
pub(crate) enum Value {
    Bool(bool),
    Nat(u64),
    Bits(u8),
    Mask(u8),
    Id(String, u64),
    Enum(String, usize, String),
    Record(Option<String>, BTreeMap<String, Val>),
    Relation(Vec<Val>),
    Option(Option<Val>),
}
pub(crate) fn node(v: Value, m: &mut Meter) -> Result<Val> {
    fn bounded(v: &Value, d: usize, m: &mut Meter) -> Result<()> {
        if d >= MAX_DEPTH {
            return Err(Problem::stopped("constructed value nesting limit"));
        }
        m.charge(1)?;
        match v {
            Value::Record(_, fs) => {
                for v in fs.values() {
                    bounded(v, d + 1, m)?;
                }
            }
            Value::Relation(rs) => {
                for v in rs {
                    bounded(v, d + 1, m)?;
                }
            }
            Value::Option(Some(v)) => bounded(v, d + 1, m)?,
            _ => (),
        }
        Ok(())
    }
    bounded(&v, 0, m)?;
    if m.work.value_nodes == MAX_NODES {
        return Err(Problem::stopped("value node limit"));
    }
    m.charge(1)?;
    m.work.value_nodes += 1;
    Ok(Rc::new(v))
}
impl Value {
    pub fn nat(&self) -> Result<u64> {
        if let Self::Nat(n) = self {
            Ok(*n)
        } else {
            Err(Problem::refused("expected Nat64"))
        }
    }
    pub fn boolean(&self) -> Result<bool> {
        if let Self::Bool(b) = self {
            Ok(*b)
        } else {
            Err(Problem::refused("expected Bool"))
        }
    }
    pub fn rows(&self) -> Result<&[Val]> {
        if let Self::Relation(rows) = self {
            Ok(rows)
        } else {
            Err(Problem::refused("expected relation value"))
        }
    }
    pub fn field(&self, n: &str) -> Result<Val> {
        if let Self::Record(_, fs) = self {
            fs.get(n)
                .cloned()
                .ok_or_else(|| Problem::refused("missing field"))
        } else {
            Err(Problem::refused("expected record value"))
        }
    }
}
pub(crate) fn compare(a: &Val, b: &Val, m: &mut Meter) -> Result<Ordering> {
    m.charge(1)?;
    m.work.comparison_nodes += 1;
    if matches!(
        &**a,
        Value::Bool(_)
            | Value::Nat(_)
            | Value::Bits(_)
            | Value::Mask(_)
            | Value::Id(..)
            | Value::Enum(..)
    ) {
        m.work.scalar_comparisons += 1;
    }
    Ok(match (&**a, &**b) {
        (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
        (Value::Nat(a), Value::Nat(b)) => a.cmp(b),
        (Value::Bits(a), Value::Bits(b)) | (Value::Mask(a), Value::Mask(b)) => a.cmp(b),
        (Value::Id(a, x), Value::Id(b, y)) => a.cmp(b).then(x.cmp(y)),
        (Value::Enum(a, x, _), Value::Enum(b, y, _)) => a.cmp(b).then(x.cmp(y)),
        (Value::Record(a, af), Value::Record(b, bf)) => {
            let mut ord = a.cmp(b).then(af.len().cmp(&bf.len()));
            for ((ak, av), (bk, bv)) in af.iter().zip(bf) {
                if ord != Ordering::Equal {
                    break;
                }
                ord = ak.cmp(bk);
                if ord == Ordering::Equal {
                    ord = compare(av, bv, m)?;
                }
            }
            ord
        }
        (Value::Relation(a), Value::Relation(b)) => {
            let mut ord = Ordering::Equal;
            for (a, b) in a.iter().zip(b) {
                ord = compare(a, b, m)?;
                if ord != Ordering::Equal {
                    break;
                }
            }
            if ord == Ordering::Equal {
                a.len().cmp(&b.len())
            } else {
                ord
            }
        }
        (Value::Option(a), Value::Option(b)) => match (a, b) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(a), Some(b)) => compare(a, b, m)?,
        },
        _ => return Err(Problem::refused("incomparable values")),
    })
}
pub(crate) fn insert(rows: &mut Vec<Val>, row: Val, m: &mut Meter) -> Result<()> {
    // Metered binary search and insertion; shifted Rc slots are charged too.
    let (mut lo, mut hi) = (0, rows.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match compare(&rows[mid], &row, m)? {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return Ok(()),
        }
    }
    if rows.len() == MAX_ROWS {
        return Err(Problem::stopped("relation row limit"));
    }
    m.charge((rows.len() - lo) as u64)?;
    m.row()?;
    rows.insert(lo, row);
    Ok(())
}
fn keys(rows: &[Val], keys: &[String], m: &mut Meter) -> Result<()> {
    if keys.is_empty() {
        return Ok(());
    }
    let mut seen: Vec<Vec<Val>> = vec![];
    for row in rows {
        let key: Vec<_> = keys.iter().map(|k| row.field(k)).collect::<Result<_>>()?;
        let (mut lo, mut hi) = (0, seen.len());
        while lo < hi {
            let mid = (lo + hi) / 2;
            let c = compare_tuple(&seen[mid], &key, m)?;
            match c {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => {
                    return Err(Problem::refused("conflicting declared relation key"))
                }
            }
        }
        m.charge((seen.len() - lo + key.len()) as u64)?;
        seen.insert(lo, key);
    }
    Ok(())
}
pub(crate) fn compare_tuple(a: &[Val], b: &[Val], m: &mut Meter) -> Result<Ordering> {
    for (a, b) in a.iter().zip(b) {
        let c = compare(a, b, m)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(a.len().cmp(&b.len()))
}

pub(crate) fn validate(v: &Val, t: &Ty, depth: usize, m: &mut Meter) -> Result<()> {
    m.charge(1)?;
    if depth >= MAX_DEPTH {
        return Err(Problem::stopped("value nesting limit"));
    }
    match (&**v, &**t) {
        (Value::Bool(_), Kind::Bool)
        | (Value::Nat(_), Kind::Nat)
        | (Value::Bits(_), Kind::Bits)
        | (Value::Mask(_), Kind::Mask) => (),
        (Value::Id(n, _), Kind::Id(t)) if n == t => (),
        (Value::Enum(n, i, s), Kind::Enum(t, ms)) if n == t && ms.get(*i) == Some(s) => (),
        (
            Value::Record(tag, fs),
            Kind::Record {
                name,
                entity,
                fields,
            },
        ) if fs.len() == fields.len()
            && tag.as_ref() == if *entity { name.as_ref() } else { None } =>
        {
            for (k, t) in fields {
                validate(
                    fs.get(k)
                        .ok_or_else(|| Problem::refused("wrong field heading"))?,
                    t,
                    depth + 1,
                    m,
                )?;
            }
        }
        (Value::Relation(rs), Kind::Rel(t, ks)) => {
            for r in rs {
                validate(r, t, depth + 1, m)?;
            }
            keys(rs, ks, m)?;
        }
        (Value::Option(v), Kind::Option(t)) => {
            if let Some(v) = v {
                validate(v, t, depth + 1, m)?;
            }
        }
        _ => return Err(Problem::refused("value does not match declared type")),
    }
    Ok(())
}

pub(crate) fn from_json(j: &Json, t: &Ty, depth: usize, m: &mut Meter) -> Result<Val> {
    if depth >= MAX_DEPTH {
        return Err(Problem::stopped("input nesting limit"));
    }
    let bad = || Problem::refused("input does not match declared type (no NULL or coercions)");
    let v = match &**t {
        Kind::Bool => Value::Bool(j.as_bool().ok_or_else(bad)?),
        Kind::Nat => Value::Nat(j.as_u64().ok_or_else(bad)?),
        Kind::Bits => {
            let n = j.as_u64().ok_or_else(bad)?;
            if n > 15 {
                return Err(bad());
            }
            Value::Bits(n as u8)
        }
        Kind::Mask => {
            let n = j.as_u64().ok_or_else(bad)?;
            if n > 31 {
                return Err(bad());
            }
            Value::Mask(n as u8)
        }
        Kind::Id(n) => Value::Id(n.clone(), j.as_u64().ok_or_else(bad)?),
        Kind::Enum(n, ms) => {
            let s = j.as_str().ok_or_else(bad)?;
            let i = ms.iter().position(|m| m == s).ok_or_else(bad)?;
            Value::Enum(n.clone(), i, s.into())
        }
        Kind::Record {
            name,
            entity,
            fields,
        } => {
            let js = j.as_object().ok_or_else(bad)?;
            if js.len() != fields.len() {
                return Err(bad());
            }
            let mut fs = BTreeMap::new();
            for (n, t) in fields {
                fs.insert(
                    n.clone(),
                    from_json(js.get(n).ok_or_else(bad)?, t, depth + 1, m)?,
                );
            }
            Value::Record(if *entity { name.clone() } else { None }, fs)
        }
        Kind::Rel(t, ks) => {
            let js = j.as_array().ok_or_else(bad)?;
            if js.len() > MAX_ROWS {
                return Err(Problem::stopped("input relation row limit"));
            }
            let mut rows = vec![];
            for j in js {
                let r = from_json(j, t, depth + 1, m)?;
                insert(&mut rows, r, m)?;
            }
            keys(&rows, ks, m)?;
            Value::Relation(rows)
        }
        Kind::Option(t) => {
            let js = j.as_object().ok_or_else(bad)?;
            if js.len() != 1 {
                return Err(bad());
            }
            if js.get("none") == Some(&Json::Bool(true)) {
                Value::Option(None)
            } else if let Some(j) = js.get("some") {
                Value::Option(Some(from_json(j, t, depth + 1, m)?))
            } else {
                return Err(bad());
            }
        }
        Kind::Cap | Kind::Outcome => {
            return Err(Problem::refused("capabilities and evidence are host-only"))
        }
    };
    node(v, m)
}

// The lexical preflight bounds memory BEFORE serde allocates its JSON tree.
// A strict visitor additionally rejects duplicate object keys (serde_json::Value
// ordinarily keeps the last duplicate, which would hide malformed input).
pub(crate) fn read_json(input: &str, m: &mut Meter) -> Result<Json> {
    if input.len() > MAX_BYTES {
        return Err(Problem::stopped("JSON byte limit"));
    }
    m.charge(input.len() as u64)?;
    m.work.input_bytes += input.len() as u64;
    let (mut depth, mut string, mut escape, mut nodes) = (0usize, false, false, 0u64);
    for b in input.bytes() {
        if string {
            if escape {
                escape = false;
            } else if b == b'\\' {
                escape = true;
            } else if b == b'"' {
                string = false;
            }
            continue;
        }
        match b {
            b'"' => {
                string = true;
                nodes += 1;
            }
            b'{' | b'[' => {
                depth += 1;
                nodes += 1;
                if depth > MAX_DEPTH + 1 {
                    return Err(Problem::stopped("JSON nesting limit"));
                }
            }
            b'}' | b']' => {
                depth = depth.saturating_sub(1);
            }
            b',' | b':' => nodes += 1,
            _ => (),
        }
        if nodes > MAX_NODES - m.work.value_nodes {
            return Err(Problem::stopped("JSON node limit"));
        }
    }
    // Counts container/string starts and separators; this is a conservative
    // upper bound on allocated JSON nodes including scalar array elements.
    let reserved = nodes + 1;
    if reserved > MAX_NODES - m.work.value_nodes {
        return Err(Problem::stopped("JSON node limit"));
    }
    m.charge(reserved)?;
    m.work.value_nodes += reserved;
    let mut d = serde_json::Deserializer::from_str(input);
    let value =
        Strict::deserialize(&mut d).map_err(|e| Problem::refused(format!("invalid JSON: {e}")))?;
    d.end()
        .map_err(|e| Problem::refused(format!("trailing JSON: {e}")))?;
    Ok(value.0)
}
struct Strict(Json);
impl<'de> Deserialize<'de> for Strict {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = Strict;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("bounded exact JSON")
            }
            fn visit_bool<E: de::Error>(self, v: bool) -> std::result::Result<Strict, E> {
                Ok(Strict(Json::Bool(v)))
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> std::result::Result<Strict, E> {
                Ok(Strict(Json::from(v)))
            }
            fn visit_i64<E: de::Error>(self, _: i64) -> std::result::Result<Strict, E> {
                Err(E::custom("negative integers are not admitted"))
            }
            fn visit_f64<E: de::Error>(self, _: f64) -> std::result::Result<Strict, E> {
                Err(E::custom("floating point is not admitted"))
            }
            fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<Strict, E> {
                Ok(Strict(Json::String(v.into())))
            }
            fn visit_string<E: de::Error>(self, v: String) -> std::result::Result<Strict, E> {
                Ok(Strict(Json::String(v)))
            }
            fn visit_unit<E: de::Error>(self) -> std::result::Result<Strict, E> {
                Err(E::custom("NULL is not admitted"))
            }
            fn visit_seq<A: SeqAccess<'de>>(
                self,
                mut a: A,
            ) -> std::result::Result<Strict, A::Error> {
                let mut vs = vec![];
                while let Some(v) = a.next_element::<Strict>()? {
                    if vs.len() == MAX_ROWS {
                        return Err(de::Error::custom("JSON array limit"));
                    }
                    vs.push(v.0);
                }
                Ok(Strict(Json::Array(vs)))
            }
            fn visit_map<A: MapAccess<'de>>(
                self,
                mut a: A,
            ) -> std::result::Result<Strict, A::Error> {
                let mut vs = serde_json::Map::new();
                while let Some(k) = a.next_key::<String>()? {
                    if vs.contains_key(&k) {
                        return Err(de::Error::custom("duplicate JSON key"));
                    }
                    if vs.len() == crate::MAX_FIELDS {
                        return Err(de::Error::custom("JSON field limit"));
                    }
                    vs.insert(k, a.next_value::<Strict>()?.0);
                }
                Ok(Strict(Json::Object(vs)))
            }
        }
        d.deserialize_any(V)
    }
}

pub(crate) fn json(v: &Val, m: &mut Meter) -> Result<String> {
    fn put(out: &mut String, s: &str, m: &mut Meter) -> Result<()> {
        // Reserve envelope headroom; never build an oversized output then test it.
        if s.len() > MAX_BYTES - 4096 - out.len() {
            return Err(Problem::stopped("serialized value byte limit"));
        }
        m.charge(s.len() as u64)?;
        m.work.output_bytes += s.len() as u64;
        out.push_str(s);
        Ok(())
    }
    fn go(v: &Val, out: &mut String, depth: usize, m: &mut Meter) -> Result<()> {
        if depth >= MAX_DEPTH {
            return Err(Problem::stopped("serialized value depth limit"));
        }
        m.charge(1)?;
        match &**v {
            Value::Bool(b) => put(out, if *b { "true" } else { "false" }, m)?,
            Value::Nat(n) | Value::Id(_, n) => put(out, &n.to_string(), m)?,
            Value::Bits(n) | Value::Mask(n) => put(out, &n.to_string(), m)?,
            Value::Enum(_, _, s) => put(out, &serde_json::to_string(s).unwrap(), m)?,
            Value::Record(_, fs) => {
                put(out, "{", m)?;
                for (i, (k, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        put(out, ",", m)?;
                    }
                    put(out, &serde_json::to_string(k).unwrap(), m)?;
                    put(out, ":", m)?;
                    go(v, out, depth + 1, m)?;
                }
                put(out, "}", m)?;
            }
            Value::Relation(rs) => {
                put(out, "[", m)?;
                for (i, r) in rs.iter().enumerate() {
                    if i > 0 {
                        put(out, ",", m)?;
                    }
                    go(r, out, depth + 1, m)?;
                }
                put(out, "]", m)?;
            }
            Value::Option(None) => put(out, "{\"none\":true}", m)?,
            Value::Option(Some(v)) => {
                put(out, "{\"some\":", m)?;
                go(v, out, depth + 1, m)?;
                put(out, "}", m)?;
            }
        }
        Ok(())
    }
    let mut out = String::new();
    go(v, &mut out, 0, m)?;
    Ok(out)
}
