//! A reading ladder on a finite setting. AuthorityEffect: None.
//!
//! Port of the Level Engine's `ladder.py`. A rung reads a key of fixed width:
//! the active datum and the entries before it on the record; a key that would
//! reach before the first entry repeats the earliest entry it can reach. A
//! program fixes at most one operation per key. `explore` enumerates every
//! program of a rung by the keys a run reads; each leaf stands for
//! `(ops + 1) ** (free keys)` programs, and the weights sum to
//! `universe_size`.
//!
//! The maps between rungs: `lift_table` (the carrier's embedding, the wider
//! key's oldest entries are ignored), `carrier_forget` (the carrier's only,
//! total, down map) and `harness_restrict` (the harness's partial
//! restriction, `NON_DESCENT` on a table that reads the oldest entry).
//!
//! Values are Python integers (`i64`); an index follows Python's rule, so a
//! negative index counts from the end and an index out of range is a
//! [`Fault::Crash`], as the Python `IndexError` was.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde_json::{json, Value};

use super::pyjson::{self, Refusal};

pub type Key = Vec<i64>;
pub type Tape = Vec<i64>;
pub type Table = BTreeMap<Key, Option<i64>>;

/// Why a computation stopped. A `Refused` is the Python `Refusal` family
/// (callers may catch it); a `Crash` is any other Python exception, which no
/// caller caught.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fault {
    Refused(Refusal),
    Crash(String),
}

impl Fault {
    pub fn refused(code: &str, detail: impl Into<String>) -> Self {
        Fault::Refused(Refusal::new(code, detail))
    }

    pub fn is_non_descent(&self) -> bool {
        matches!(self, Fault::Refused(r) if r.code == "NON_DESCENT")
    }

    pub fn code(&self) -> String {
        match self {
            Fault::Refused(r) => r.code.clone(),
            Fault::Crash(_) => "LEVEL_ENGINE_CRASH".to_owned(),
        }
    }
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fault::Refused(r) => write!(f, "{r}"),
            Fault::Crash(detail) => write!(f, "LEVEL_ENGINE_CRASH: {detail}"),
        }
    }
}

impl From<Refusal> for Fault {
    fn from(r: Refusal) -> Self {
        Fault::Refused(r)
    }
}

pub type Out<T> = Result<T, Fault>;

/// Python's `seq[i]` position for a sequence of this length.
pub fn py_index(len: usize, i: i64) -> Out<usize> {
    let n = len as i64;
    let k = if i < 0 { n + i } else { i };
    if k < 0 || k >= n {
        return Err(Fault::Crash(format!(
            "index {i} out of range for length {len}"
        )));
    }
    Ok(k as usize)
}

/// Python's `k[len(k) - width:]`.
pub fn py_tail(k: &[i64], width: usize) -> Key {
    let len = k.len() as i64;
    let mut start = len - width as i64;
    if start < 0 {
        start = (len + start).max(0);
    }
    k[start as usize..].to_vec()
}

/// A finite carrier and its operations in index order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Setting {
    pub n: i64,
    pub ops: Vec<Vec<i64>>,
}

impl Setting {
    pub fn new(n: i64, ops: Vec<Vec<i64>>) -> Out<Self> {
        if n < 1 || ops.is_empty() {
            return Err(Fault::refused(
                "SETTING",
                "a setting needs a datum and an operation",
            ));
        }
        for op in &ops {
            if op.len() as i64 != n || op.iter().any(|y| !(0..n).contains(y)) {
                return Err(Fault::refused("SETTING", "an operation leaves the carrier"));
            }
        }
        Ok(Self { n, ops })
    }

    pub fn to_json(&self) -> Value {
        json!({"n": self.n, "ops": self.ops})
    }

    fn apply(&self, op: i64, datum: i64) -> Out<i64> {
        let row = &self.ops[py_index(self.ops.len(), op)?];
        Ok(row[py_index(row.len(), datum)?])
    }
}

/// One class of programs: those agreeing on the keys this run read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Leaf {
    pub assign: Vec<(Key, Option<i64>)>,
    pub tape: Tape,
    pub weight: BigUint,
}

impl Leaf {
    pub fn table(&self) -> Table {
        self.assign.iter().cloned().collect()
    }
}

/// The key a rung of this width reads when the active datum is `tape[i]`.
pub fn key_at(tape: &[i64], i: usize, width: usize) -> Out<Key> {
    if width < 1 {
        return Err(Fault::refused("KEY_WIDTH", "a key has a width"));
    }
    (0..width)
        .map(|t| {
            let at = (i as i64 - width as i64 + 1 + t as i64).max(0) as usize;
            tape.get(at)
                .copied()
                .ok_or_else(|| Fault::Crash(format!("tape index {at} out of range")))
        })
        .collect()
}

/// Every key of this width, in lexicographic order.
pub fn keys(width: usize, s: &Setting) -> Vec<Key> {
    let mut out: Vec<Key> = vec![Vec::new()];
    for _ in 0..width {
        out = out
            .into_iter()
            .flat_map(|k| {
                (0..s.n).map(move |x| {
                    let mut next = k.clone();
                    next.push(x);
                    next
                })
            })
            .collect();
    }
    out
}

fn pow_big(base: usize, exponent: u64) -> BigUint {
    let mut out = BigUint::one();
    let b = BigUint::from(base);
    for _ in 0..exponent {
        out *= &b;
    }
    out
}

/// Largest number of keys (`n^width`) a rung may have. Above it the universe
/// `(ops + 1)^(n^width)` is not enumerated or sized.
pub const MAX_KEY_COUNT: u64 = 1 << 20;

/// Largest number of leaves `explore` will produce before refusing.
pub const MAX_EXPLORE_LEAVES: usize = 1 << 16;

/// Largest fuel `explore` accepts. Fuel is also the recursion depth, so a run
/// that cycles through keys it has already fixed cannot exhaust the stack.
pub const MAX_EXPLORE_FUEL: i64 = 1 << 10;

/// `n^width`, checked: refused on overflow or above `MAX_KEY_COUNT`.
pub fn key_count(width: usize, s: &Setting) -> Out<u64> {
    let too_large = || {
        Fault::refused(
            "KEY_COUNT_TOO_LARGE",
            format!(
                "{}^{width} keys exceeds the ceiling {MAX_KEY_COUNT}",
                s.n
            ),
        )
    };
    let exponent = u32::try_from(width).map_err(|_| too_large())?;
    let count = (s.n as u64).checked_pow(exponent).ok_or_else(too_large)?;
    if count > MAX_KEY_COUNT {
        return Err(too_large());
    }
    Ok(count)
}

/// Every deterministic program of this rung: an operation or none per key.
pub fn universe_size(width: usize, s: &Setting) -> Out<BigUint> {
    Ok(pow_big(s.ops.len() + 1, key_count(width, s)?))
}

/// The carrier's runner at this reader. With `strict`, a key the table does
/// not mention is refused instead of read as none.
pub fn run(
    table: &Table,
    width: usize,
    s: &Setting,
    start: i64,
    fuel: i64,
    strict: bool,
) -> Out<Tape> {
    let mut tape = vec![start];
    let mut fuel = fuel;
    while fuel > 0 {
        let k = key_at(&tape, tape.len() - 1, width)?;
        if strict && !table.contains_key(&k) {
            return Err(Fault::refused(
                "UNREAD_KEY",
                format!(
                    "the run reads {}, which the table does not fix",
                    py_tuple(&k)
                ),
            ));
        }
        let Some(Some(op)) = table.get(&k) else { break };
        let next = s.apply(*op, *tape.last().unwrap_or(&start))?;
        tape.push(next);
        fuel -= 1;
    }
    Ok(tape)
}

fn leaf(assign: &Table, tape: &[i64], total_keys: u64, n_ops: usize) -> Leaf {
    Leaf {
        assign: assign.iter().map(|(k, v)| (k.clone(), *v)).collect(),
        tape: tape.to_vec(),
        weight: pow_big(n_ops + 1, total_keys - assign.len() as u64),
    }
}

/// Every program of the rung, grouped by the keys its run from `start` reads.
///
/// Refused when `fuel` is negative or above `MAX_EXPLORE_FUEL`, when the rung has
/// more than `MAX_KEY_COUNT` keys, or when more than `MAX_EXPLORE_LEAVES` leaves
/// would be produced.
pub fn explore(width: usize, s: &Setting, start: i64, fuel: i64) -> Out<Vec<Leaf>> {
    if fuel < 0 {
        return Err(Fault::refused(
            "NEGATIVE_FUEL",
            format!("fuel must be at least 0, got {fuel}"),
        ));
    }
    if fuel > MAX_EXPLORE_FUEL {
        return Err(Fault::refused(
            "FUEL_TOO_LARGE",
            format!("fuel {fuel} exceeds the ceiling {MAX_EXPLORE_FUEL}"),
        ));
    }
    let total = key_count(width, s)?;
    let mut choices: Vec<Option<i64>> = vec![None];
    choices.extend((0..s.ops.len() as i64).map(Some));
    let mut out = Vec::new();
    explore_go(
        width,
        s,
        &choices,
        total,
        vec![start],
        Table::new(),
        fuel,
        &mut out,
    )?;
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn explore_go(
    width: usize,
    s: &Setting,
    choices: &[Option<i64>],
    total: u64,
    tape: Vec<i64>,
    assign: Table,
    left: i64,
    out: &mut Vec<Leaf>,
) -> Out<()> {
    if out.len() >= MAX_EXPLORE_LEAVES {
        return Err(Fault::refused(
            "EXPLORE_TOO_LARGE",
            format!("more than {MAX_EXPLORE_LEAVES} leaves"),
        ));
    }
    let k = key_at(&tape, tape.len() - 1, width)?;
    if left <= 0 {
        out.push(leaf(&assign, &tape, total, s.ops.len()));
        return Ok(());
    }
    let options: Vec<Option<i64>> = match assign.get(&k) {
        Some(v) => vec![*v],
        None => choices.to_vec(),
    };
    for op in options {
        let mut next = assign.clone();
        next.insert(k.clone(), op);
        match op {
            None => out.push(leaf(&next, &tape, total, s.ops.len())),
            Some(op) => {
                let mut longer = tape.clone();
                longer.push(s.apply(op, *tape.last().unwrap_or(&0))?);
                explore_go(width, s, choices, total, longer, next, left - 1, out)?;
            }
        }
    }
    Ok(())
}

pub fn big_json(n: &BigUint) -> Value {
    let text = n.to_string();
    match text.parse::<u64>() {
        Ok(v) => json!(v),
        Err(_) => serde_json::from_str(&text).unwrap_or(Value::String(text)),
    }
}

pub fn table_json(entries: &[(Key, Option<i64>)]) -> Value {
    Value::Array(entries.iter().map(|(k, v)| json!([k, v])).collect())
}

pub fn leaves_digest(leaves: &[Leaf]) -> Out<String> {
    let rows: Vec<Value> = leaves
        .iter()
        .map(|lf| json!([table_json(&lf.assign), lf.tape, big_json(&lf.weight)]))
        .collect();
    Ok(pyjson::digest_of(&Value::Array(rows))?)
}

/// Pairs of positions with one key and two successors.
pub fn collisions(tape: &[i64], width: usize) -> Out<Vec<(usize, usize)>> {
    let mut out = Vec::new();
    let last = tape.len().saturating_sub(1);
    for i in 0..last {
        for j in i + 1..last {
            if key_at(tape, i, width)? == key_at(tape, j, width)? && tape[i + 1] != tape[j + 1] {
                out.push((i, j));
            }
        }
    }
    Ok(out)
}

pub fn functional(tape: &[i64], width: usize) -> Out<bool> {
    Ok(collisions(tape, width)?.is_empty())
}

pub type Minimum = Vec<(Key, i64)>;

/// Every least program of this rung whose run writes the demand, in order.
pub fn minima(width: usize, s: &Setting, demand: &[i64]) -> Out<Vec<Minimum>> {
    let start = *demand
        .first()
        .ok_or_else(|| Fault::Crash("empty demand".to_owned()))?;
    let mut found = Vec::new();
    for lf in explore(width, s, start, demand.len() as i64 - 1)? {
        if lf.tape == demand {
            let fixed: Minimum = lf
                .assign
                .iter()
                .filter_map(|(k, v)| v.map(|v| (k.clone(), v)))
                .collect();
            if fixed.len() != lf.assign.len() {
                continue;
            }
            found.push(fixed);
        }
    }
    found.sort();
    Ok(found)
}

/// The carrier's embedding: the wider key's older entries are ignored.
pub fn lift_table(
    table: &Table,
    source_width: usize,
    target_width: usize,
    s: &Setting,
) -> Out<Table> {
    if target_width <= source_width {
        return Err(Fault::refused("LIFT_WIDTH", "a lift reads a wider key"));
    }
    let mut out = Table::new();
    for k in keys(target_width, s) {
        let suffix = k[target_width - source_width..].to_vec();
        if let Some(v) = table.get(&suffix) {
            out.insert(k, *v);
        }
    }
    Ok(out)
}

/// `Record.forget`: a width-two program read at the key whose previous is the
/// active datum. Total.
pub fn carrier_forget(table: &Table, s: &Setting) -> Table {
    (0..s.n)
        .map(|x| (vec![x], table.get(&vec![x, x]).copied().flatten()))
        .collect()
}

/// The partial restriction this harness defines. Not the carrier's.
pub fn harness_restrict(table: &Table, source_width: usize, _s: &Setting) -> Out<Table> {
    let mut out = Table::new();
    for (k, v) in table {
        let suffix = py_tail(k, source_width);
        if let Some(prev) = out.get(&suffix) {
            if prev != v {
                return Err(Fault::refused(
                    "NON_DESCENT",
                    format!("the table reads the older entry at {}", py_tuple(&suffix)),
                ));
            }
        }
        out.insert(suffix, *v);
    }
    Ok(out)
}

/// Every program of a rung as a full table. Only for small rungs.
pub fn full_tables(width: usize, s: &Setting) -> Out<Vec<Table>> {
    let size = universe_size(width, s)?;
    if size > BigUint::from(4096u32) {
        return Err(Fault::refused(
            "UNIVERSE_TOO_LARGE",
            format!("{size} programs"),
        ));
    }
    let ks = keys(width, s);
    let mut choices: Vec<Option<i64>> = vec![None];
    choices.extend((0..s.ops.len() as i64).map(Some));
    let mut combos: Vec<Vec<Option<i64>>> = vec![Vec::new()];
    for _ in 0..ks.len() {
        combos = combos
            .into_iter()
            .flat_map(|c| {
                choices.iter().map(move |ch| {
                    let mut next = c.clone();
                    next.push(*ch);
                    next
                })
            })
            .collect();
    }
    Ok(combos
        .into_iter()
        .map(|combo| ks.iter().cloned().zip(combo).collect())
        .collect())
}

/// Python's repr of a tuple of integers.
pub fn py_tuple(k: &[i64]) -> String {
    let parts: Vec<String> = k.iter().map(|x| x.to_string()).collect();
    if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    }
}

/// Python's repr of a list of integers.
pub fn py_list(k: &[i64]) -> String {
    let parts: Vec<String> = k.iter().map(|x| x.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

pub fn is_zero(n: &BigUint) -> bool {
    n.is_zero()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(entries: &[(&[i64], Option<i64>)]) -> Table {
        entries.iter().map(|(k, v)| (k.to_vec(), *v)).collect()
    }

    #[test]
    fn key_padding_follows_the_carrier() {
        assert_eq!(key_at(&[0], 0, 3).unwrap(), vec![0, 0, 0]);
        assert_eq!(key_at(&[0, 1], 1, 3).unwrap(), vec![0, 0, 1]);
        assert_eq!(key_at(&[0, 1, 2, 0, 1], 4, 3).unwrap(), vec![2, 0, 1]);
        assert_eq!(key_at(&[0], 0, 0).unwrap_err().code(), "KEY_WIDTH");
    }

    #[test]
    fn setting_refusals() {
        assert_eq!(
            Setting::new(0, vec![vec![0]]).unwrap_err().code(),
            "SETTING"
        );
        assert_eq!(
            Setting::new(2, vec![vec![0, 2]]).unwrap_err().code(),
            "SETTING"
        );
        assert_eq!(
            Setting::new(1, vec![vec![0]]).unwrap().to_json(),
            json!({"n": 1, "ops": [[0]]})
        );
    }

    #[test]
    fn explore_and_universe_refuse_unbounded_requests() {
        let s = Setting::new(2, vec![vec![1, 0]]).unwrap();
        // 2^64 keys: refused instead of wrapping to 0 (and a universe of 1).
        assert_eq!(key_count(64, &s).unwrap_err().code(), "KEY_COUNT_TOO_LARGE");
        assert_eq!(universe_size(64, &s).unwrap_err().code(), "KEY_COUNT_TOO_LARGE");
        assert_eq!(key_count(21, &s).unwrap_err().code(), "KEY_COUNT_TOO_LARGE");
        assert_eq!(key_count(20, &s).unwrap(), 1 << 20);
        // Negative fuel: refused instead of recursing without bound.
        assert_eq!(explore(1, &s, 0, -1).unwrap_err().code(), "NEGATIVE_FUEL");
        assert_eq!(explore(1, &s, 0, 0).unwrap().len(), 1);
        // Fuel is the recursion depth: a huge budget is refused up front.
        assert_eq!(explore(1, &s, 0, 1 << 40).unwrap_err().code(), "FUEL_TOO_LARGE");
        // At the ceiling, a run cycling through already-fixed keys returns, not overflows.
        let flip = Setting::new(2, vec![vec![1, 0]]).unwrap();
        assert!(!explore(1, &flip, 0, MAX_EXPLORE_FUEL).unwrap().is_empty());
    }

    #[test]
    fn explore_covers_the_universe() {
        let s = Setting::new(3, vec![vec![1, 2, 0], vec![0, 0, 0], vec![1, 2, 2]]).unwrap();
        for w in [1, 2] {
            let total: BigUint = explore(w, &s, 0, 3)
                .unwrap()
                .iter()
                .map(|l| l.weight.clone())
                .sum();
            assert_eq!(total, universe_size(w, &s).unwrap());
        }
        assert_eq!(minima(2, &s, &[0, 1, 0, 0]).unwrap().len(), 2);
        assert_eq!(minima(3, &s, &[0, 1, 2, 0, 1, 0]).unwrap().len(), 16);
        assert!(minima(1, &s, &[0, 1, 0, 0]).unwrap().is_empty());
    }

    #[test]
    fn runner_strictness_and_maps() {
        let s = Setting::new(2, vec![vec![1, 0], vec![0, 1]]).unwrap();
        assert_eq!(
            run(&Table::new(), 1, &s, 0, 2, true).unwrap_err().code(),
            "UNREAD_KEY"
        );
        assert_eq!(run(&Table::new(), 1, &s, 0, 2, false).unwrap(), vec![0]);
        assert_eq!(
            lift_table(&t(&[(&[0], Some(0))]), 2, 1, &s)
                .unwrap_err()
                .code(),
            "LIFT_WIDTH"
        );
        let small = t(&[(&[0], Some(0)), (&[1], None)]);
        let lifted = lift_table(&small, 1, 2, &s).unwrap();
        assert_eq!(carrier_forget(&lifted, &s), small);
        assert_eq!(harness_restrict(&lifted, 1, &s).unwrap(), small);
        let reads_old = t(&[(&[0, 0], Some(0)), (&[1, 0], Some(1))]);
        assert!(harness_restrict(&reads_old, 1, &s)
            .unwrap_err()
            .is_non_descent());
        let big = Setting::new(3, vec![vec![0, 0, 0]]).unwrap();
        assert_eq!(
            full_tables(3, &big).unwrap_err().code(),
            "UNIVERSE_TOO_LARGE"
        );
        assert_eq!(full_tables(1, &s).unwrap().len(), 9);
    }

    #[test]
    fn python_tail_and_index_rules() {
        assert_eq!(py_tail(&[1, 2], 3), vec![2]);
        assert_eq!(py_tail(&[1, 2, 3], 2), vec![2, 3]);
        assert_eq!(py_tail(&[1, 2], 0), Vec::<i64>::new());
        assert_eq!(py_index(3, -1).unwrap(), 2);
        assert!(py_index(3, 3).is_err());
        assert_eq!(py_tuple(&[3]), "(3,)");
    }
}
