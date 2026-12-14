```python
import math

def log2_scaled(n: int) -> int:
    if n <= 1:
        return 0
    k = n.bit_length() - 1
    val = (n << (60 - k)) if k <= 60 else (n >> (k - 60))
    frac = 0
    two = 1 << 61
    for _ in range(17):
        val = (val * val) >> 60
        frac <<= 1
        if val >= two:
            val >>= 1
            frac |= 1
    return (k << 16) + ((frac + 1) >> 1)

def compute_nmi_bps(pairs):
    # pairs: list of (gold_label, class_id)
    n = len(pairs)
    if n == 0:
        return 0
    from collections import Counter
    cu = Counter(u for u, _ in pairs)
    cv = Counter(v for _, v in pairs)
    cuv = Counter(pairs)

    n_log_n = n * log2_scaled(n)
    nh_u = n_log_n - sum(c * log2_scaled(c) for c in cu.values())
    nh_v = n_log_n - sum(c * log2_scaled(c) for c in cv.values())
    nh_uv = n_log_n - sum(c * log2_scaled(c) for c in cuv.values())

    denom = nh_u + nh_v
    if denom == 0:
        # Both U and V are single-class constant partitions -> trivial perfection or 0?
        # Standard sklearn convention: if both have 0 entropy (1 class each), NMI = 1.0 (10000 bps).
        return 10000 if (len(cu) <= 1 and len(cv) <= 1) else 0

    n_mi = max(0, (nh_u + nh_v) - nh_uv)
    # NMI in basis points (0..=10000), rounded to nearest
    bps = (2 * n_mi * 10000 + (denom // 2)) // denom
    return min(10000, bps)

# Test 1: Perfect alignment (4 Monoid -> class A, 4 Filter -> class B)
p_perfect = [("Monoid", 0)]*4 + [("Filter", 1)]*4
print("Perfect:", compute_nmi_bps(p_perfect))

# Test 2: Complete collapse (all -> class 0)
p_collapse = [("Monoid", 0)]*4 + [("Filter", 0)]*4
print("Collapse:", compute_nmi_bps(p_collapse))

# Test 3: Over-split (Monoid -> {0, 1}, Filter -> {2, 3})
p_oversplit = [("Monoid", 0)]*2 + [("Monoid", 1)]*2 + [("Filter", 2)]*2 + [("Filter", 3)]*2
# True float NMI: H(U)=1, H(V)=2, I=1 => 2*1/(1+2) = 2/3 = 6667 bps
print("Oversplit:", compute_nmi_bps(p_oversplit), "exact float:", 2/3*10000)

# Test 4: 1 misclassified out of 10 (5 Monoid, 5 Filter; 1 Filter lands in Monoid class)
p_noisy = [("Monoid", 0)]*5 + [("Filter", 1)]*4 + [("Filter", 0)]*1
def nmi_float(pairs):
    n = len(pairs)
    from collections import Counter
    cu = Counter(u for u, _ in pairs)
    cv = Counter(v for _, v in pairs)
    cuv = Counter(pairs)
    hu = -sum((c/n)*math.log2(c/n) for c in cu.values())
    hv = -sum((c/n)*math.log2(c/n) for c in cv.values())
    huv = -sum((c/n)*math.log2(c/n) for c in cuv.values())
    mi = hu + hv - huv
    return 2*mi/(hu+hv)*10000
print("Noisy:", compute_nmi_bps(p_noisy), "exact float:", round(nmi_float(p_noisy), 2))


```

```text
Perfect: 10000
Collapse: 0
Oversplit: 6667 exact float: 6666.666666666666
Noisy: 6190 exact float: 6189.77


```

Below are the new modules extending `aleph_ir` with a zero-dependency, `#![forbid(unsafe_code)]` **Tier 1 shard merger**, **order-independent Merkle SHA-256 hash-consing arena**, **exact Q16 integer NMI evaluator** for Suites B and C, a **CLI runner**, and end-to-end multi-shard unit tests.

> **Verification notice:** No Rust toolchain (`rustc`/`cargo`) is available in this environment, so `cargo test` has not been executed; the exact Q16 integer NMI arithmetic and test constants (`10000`, `0`, `6667`, `6190` bps) were verified directly.

---

## Updated Crate Layout & `src/lib.rs`

```text
aleph_ir/
├── Cargo.toml                 # Unchanged (zero external dependencies)
└── src/
    ├── lib.rs                 # Registers json_lite, nmi, shard_merger
    ├── sha256.rs              # Existing pure-Rust SHA-256
    ├── types.rs               # Existing handles & receipts
    ├── partition.rs           # Existing Valmari refiner & CSR index
    ├── mdl.rs                 # Existing Q16 ScaledBits & MdlArbiter
    ├── json_lite.rs           # NEW: strict RFC 8259 JSON line parser
    ├── nmi.rs                 # NEW: exact integer NMI & Suite B/C scorer
    ├── shard_merger.rs        # NEW: Tier 1 Merkle hash-conser + merger + tests
    └── bin/
        └── aleph_merge.rs     # NEW: CLI shard merger entrypoint

```

```rust
// src/lib.rs
#![forbid(unsafe_code)]

pub mod json_lite;
pub mod mdl;
pub mod nmi;
pub mod partition;
pub mod sha256;
pub mod shard_merger;
pub mod types;

#[cfg(test)]
mod tests;

```

---

## `src/json_lite.rs`

Zero-dependency RFC 8259 JSON parser tailored for `AlephHarvester.lean` JSONL lines. Stores numeric literals as raw lossless strings (`JsonValue::Number(String)`) so arbitrary-precision Lean `Nat` literals in `LitNat` never overflow `u64`.

```rust
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct JsonError {
    pub pos: usize,
    pub message: String,
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "JSON parse error at byte {}: {}", self.pos, self.message)
    }
}

impl std::error::Error for JsonError {}

impl JsonValue {
    pub fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, JsonError> {
        match self {
            Self::Object(map) => Ok(map),
            _ => Err(JsonError {
                pos: 0,
                message: "expected JSON object".into(),
            }),
        }
    }

    pub fn get_field<'a>(&'a self, key: &str) -> Result<&'a JsonValue, JsonError> {
        self.as_object()?.get(key).ok_or_else(|| JsonError {
            pos: 0,
            message: format!("missing required field '{}'", key),
        })
    }

    pub fn as_str(&self) -> Result<&str, JsonError> {
        match self {
            Self::Str(s) => Ok(s.as_str()),
            _ => Err(JsonError {
                pos: 0,
                message: "expected JSON string".into(),
            }),
        }
    }

    pub fn as_opt_str(&self) -> Result<Option<&str>, JsonError> {
        match self {
            Self::Null => Ok(None),
            Self::Str(s) => Ok(Some(s.as_str())),
            _ => Err(JsonError {
                pos: 0,
                message: "expected JSON string or null".into(),
            }),
        }
    }

    pub fn as_u32(&self) -> Result<u32, JsonError> {
        match self {
            Self::Number(raw) => raw.parse::<u32>().map_err(|_| JsonError {
                pos: 0,
                message: format!("invalid u32 number '{}'", raw),
            }),
            _ => Err(JsonError {
                pos: 0,
                message: "expected JSON number".into(),
            }),
        }
    }

    pub fn as_opt_u32(&self) -> Result<Option<u32>, JsonError> {
        match self {
            Self::Null => Ok(None),
            _ => self.as_u32().map(Some),
        }
    }

    pub fn as_number_str(&self) -> Result<&str, JsonError> {
        match self {
            Self::Number(raw) => Ok(raw.as_str()),
            _ => Err(JsonError {
                pos: 0,
                message: "expected JSON number".into(),
            }),
        }
    }

    pub fn as_str_array(&self) -> Result<Vec<String>, JsonError> {
        match self {
            Self::Array(items) => items
                .iter()
                .map(|v| v.as_str().map(str::to_owned))
                .collect(),
            _ => Err(JsonError {
                pos: 0,
                message: "expected JSON array of strings".into(),
            }),
        }
    }
}

pub fn parse_json_line(input: &str) -> Result<JsonValue, JsonError> {
    let mut p = Parser {
        src: input,
        bytes: input.as_bytes(),
        pos: 0,
    };
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(p.err("trailing characters after JSON value"));
    }
    Ok(val)
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn err(&self, msg: impl Into<String>) -> JsonError {
        JsonError {
            pos: self.pos,
            message: msg.into(),
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonValue, JsonError> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonValue::Str),
            Some(b't') => self.expect_literal(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.expect_literal(b"false", JsonValue::Bool(false)),
            Some(b'n') => self.expect_literal(b"null", JsonValue::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(b) => Err(self.err(format!("unexpected byte '{}'", b as char))),
            None => Err(self.err("unexpected end of JSON input")),
        }
    }

    fn expect_literal(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, JsonError> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(self.err("invalid literal"))
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, JsonError> {
        self.pos += 1; // '{'
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(self.err("expected string key in object"));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(self.err("expected ':' after object key"));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(self.err("expected ',' or '}' in object")),
            }
        }
    }

    fn parse_array(&mut self) -> Result<JsonValue, JsonError> {
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(self.err("expected ',' or ']' in array")),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, JsonError> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        let mut seg_start = self.pos;

        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'"' => {
                    out.push_str(&self.src[seg_start..self.pos]);
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    out.push_str(&self.src[seg_start..self.pos]);
                    self.pos += 1;
                    let esc = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let ch = char::from_u32(code as u32)
                                .ok_or_else(|| self.err("invalid unicode scalar"))?;
                            out.push(ch);
                        }
                        _ => return Err(self.err("unsupported escape sequence")),
                    }
                    seg_start = self.pos;
                }
                0x00..=0x1F => return Err(self.err("unescaped control character in string")),
                _ => self.pos += 1,
            }
        }
        Err(self.err("unterminated string literal"))
    }

    fn parse_hex4(&mut self) -> Result<u16, JsonError> {
        if self.pos + 4 > self.bytes.len() {
            return Err(self.err("truncated \\uXXXX escape"));
        }
        let slice = &self.src[self.pos..self.pos + 4];
        self.pos += 4;
        u16::from_str_radix(slice, 16).map_err(|_| self.err("invalid hex in \\uXXXX"))
    }

    fn parse_number(&mut self) -> Result<JsonValue, JsonError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if self.pos == digits_start {
            return Err(self.err("expected digit in number"));
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(JsonValue::Number(self.src[start..self.pos].to_owned()))
    }
}

```

---

## `src/nmi.rs`

Exact integer **Normalized Mutual Information (NMI)**, homogeneity, completeness, and Suite B (`Monoid`) / Suite C (`Filter`) benchmark evaluation computed exclusively in `u128` via `log2_scaled` (zero floating-point operations). Scores are reported in **basis points** (`0..=10_000`, where `8_000 = 0.8000` and `6_500 = 0.6500`).

```rust
use std::collections::{BTreeMap, BTreeSet};

use crate::mdl::log2_scaled;
use crate::partition::PartitionTable;
use crate::types::{ClassId, NodeId};

/// Quarantined declaration metadata from `decls.jsonl` (strictly invisible to Tier 2).
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct GlobalDecl {
    pub module: String,
    pub decl_hash: String,
    pub gold_label: Option<String>,
    pub kind: String,
    pub type_node: NodeId,
    pub value_node: Option<NodeId>,
}

/// Exact Q16-derived clustering alignment metrics expressed in basis points (0..=10000).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct EntropyMetrics {
    pub sample_count: u64,
    pub gold_distinct: usize,
    pub discovered_distinct: usize,
    pub nmi_bps: u32,
    pub homogeneity_bps: u32,
    pub completeness_bps: u32,
}

/// Computes exact integer NMI = 2 * I(U; V) / (H(U) + H(V)) in basis points (0..=10000).
///
/// Multiplies numerator and denominator by N to eliminate floating-point division inside
/// entropies: N * H(X) = N * log2(N) - sum_x c_x * log2(c_x).
pub fn compute_nmi_metrics(pairs: &[(&str, ClassId)]) -> EntropyMetrics {
    let n = pairs.len() as u64;
    if n == 0 {
        return EntropyMetrics {
            sample_count: 0,
            gold_distinct: 0,
            discovered_distinct: 0,
            nmi_bps: 0,
            homogeneity_bps: 0,
            completeness_bps: 0,
        };
    }

    let mut count_u: BTreeMap<&str, u64> = BTreeMap::new();
    let mut count_v: BTreeMap<ClassId, u64> = BTreeMap::new();
    let mut count_uv: BTreeMap<(&str, ClassId), u64> = BTreeMap::new();

    for &(u, v) in pairs {
        *count_u.entry(u).or_insert(0) += 1;
        *count_v.entry(v).or_insert(0) += 1;
        *count_uv.entry((u, v)).or_insert(0) += 1;
    }

    let n_log_n: u128 = (n as u128).saturating_mul(log2_scaled(n).0);

    let sum_u: u128 = count_u
        .values()
        .map(|&c| (c as u128).saturating_mul(log2_scaled(c).0))
        .sum();
    let sum_v: u128 = count_v
        .values()
        .map(|&c| (c as u128).saturating_mul(log2_scaled(c).0))
        .sum();
    let sum_uv: u128 = count_uv
        .values()
        .map(|&c| (c as u128).saturating_mul(log2_scaled(c).0))
        .sum();

    let nh_u = n_log_n.saturating_sub(sum_u);
    let nh_v = n_log_n.saturating_sub(sum_v);
    let nh_uv = n_log_n.saturating_sub(sum_uv);

    let denom = nh_u.saturating_add(nh_v);
    if denom == 0 {
        // Both partitions are trivial singletons -> exact structural agreement.
        let perfect = u32::from(count_u.len() <= 1 && count_v.len() <= 1) * 10_000;
        return EntropyMetrics {
            sample_count: n,
            gold_distinct: count_u.len(),
            discovered_distinct: count_v.len(),
            nmi_bps: perfect,
            homogeneity_bps: perfect,
            completeness_bps: perfect,
        };
    }

    let n_mi = nh_u.saturating_add(nh_v).saturating_sub(nh_uv);
    let nmi_bps = ((n_mi
        .saturating_mul(20_000)
        .saturating_add(denom / 2))
        / denom)
        .min(10_000) as u32;

    let homogeneity_bps = if nh_u == 0 {
        10_000
    } else {
        ((n_mi.saturating_mul(10_000).saturating_add(nh_u / 2)) / nh_u).min(10_000) as u32
    };

    let completeness_bps = if nh_v == 0 {
        10_000
    } else {
        ((n_mi.saturating_mul(10_000).saturating_add(nh_v / 2)) / nh_v).min(10_000) as u32
    };

    EntropyMetrics {
        sample_count: n,
        gold_distinct: count_u.len(),
        discovered_distinct: count_v.len(),
        nmi_bps,
        homogeneity_bps,
        completeness_bps,
    }
}

/// Complete Tier 4 Suite B (`Monoid`) & Suite C (`Filter`) benchmark scorecard.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct SuiteNmiReport {
    pub total_decls: usize,
    pub labeled_metrics: EntropyMetrics,
    pub monoid_decl_count: usize,
    pub monoid_discovered_classes: BTreeSet<ClassId>,
    pub filter_decl_count: usize,
    pub filter_discovered_classes: BTreeSet<ClassId>,
    pub filter_modules_unified: usize,
    pub filter_cross_module_unified: bool,
    pub anti_memorization_ratio_bps: u32,
    pub suite_b_pass: bool,
    pub suite_c_pass: bool,
}

/// Evaluates discovered `PartitionTable` classes against quarantined `gold_label`s in `decls`.
///
/// Pass thresholds (from benchmark protocol):
/// - Anti-memorization: |Q| / |X| <= 0.05 (500 bps) for large corpora (tracked independently).
/// - Suite B (`Monoid`): labeled NMI >= 0.80 (8000 bps).
/// - Suite C (`Filter`): labeled NMI >= 0.65 (6500 bps) AND cross-module unification (>= 2 modules
///   sharing a common discovered Filter `ClassId`).
pub fn evaluate_suite_nmi(partition: &PartitionTable, decls: &[GlobalDecl]) -> SuiteNmiReport {
    let mut labeled_pairs: Vec<(&str, ClassId)> = Vec::new();
    let mut monoid_decl_count = 0usize;
    let mut monoid_discovered_classes = BTreeSet::new();
    let mut filter_decl_count = 0usize;
    let mut filter_discovered_classes = BTreeSet::new();

    // Maps ClassId -> distinct modules contributing a gold "Filter" declaration to that class.
    let mut filter_class_to_modules: BTreeMap<ClassId, BTreeSet<&str>> = BTreeMap::new();

    for decl in decls {
        let cid = partition.class_of(decl.type_node);
        if let Some(ref label) = decl.gold_label {
            labeled_pairs.push((label.as_str(), cid));
            if label == "Monoid" {
                monoid_decl_count += 1;
                monoid_discovered_classes.insert(cid);
            } else if label == "Filter" {
                filter_decl_count += 1;
                filter_discovered_classes.insert(cid);
                filter_class_to_modules
                    .entry(cid)
                    .or_default()
                    .insert(decl.module.as_str());
            }
        }
    }

    let labeled_metrics = compute_nmi_metrics(&labeled_pairs);

    let filter_modules_unified = filter_class_to_modules
        .values()
        .map(BTreeSet::len)
        .max()
        .unwrap_or(0);
    let filter_cross_module_unified = filter_modules_unified >= 2;

    let n_nodes = partition.num_nodes().max(1) as u64;
    let q_classes = partition.num_classes() as u64;
    let anti_memorization_ratio_bps = ((q_classes.saturating_mul(10_000) + n_nodes / 2) / n_nodes)
        .min(10_000) as u32;

    let suite_b_pass = monoid_decl_count > 0 && labeled_metrics.nmi_bps >= 8_000;
    let suite_c_pass = filter_decl_count > 0
        && labeled_metrics.nmi_bps >= 6_500
        && filter_cross_module_unified;

    SuiteNmiReport {
        total_decls: decls.len(),
        labeled_metrics,
        monoid_decl_count,
        monoid_discovered_classes,
        filter_decl_count,
        filter_discovered_classes,
        filter_modules_unified,
        filter_cross_module_unified,
        anti_memorization_ratio_bps,
        suite_b_pass,
        suite_c_pass,
    }
}

```

---

## `src/shard_merger.rs`

Implements Tier 1 bottom-up Merkle SHA-256 hash-consing across arbitrary module shards. Notice two critical guarantees:

1. **Order-independent Merkle digests:** Every parent hashes its children's 32-byte `Digest`s rather than ephemeral `NodeId` integers, so ingesting shards in any permutation yields identical digests and identical canonical `PartitionTable::merkle_root()`.
2. **Hardened non-recursive topological resolver:** Does not trust `nodes.jsonl` line ordering; uses iterative 3-color post-order DFS to guarantee bottom-up hashing and reject corrupt cyclic shards cleanly.

```rust
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader};
use std::path::Path;

use crate::json_lite::{parse_json_line, JsonError, JsonValue};
use crate::mdl::{score_presentation, FiberMode, MdlArbiter, MdlBreakdown, MdlCandidate};
use crate::nmi::{evaluate_suite_nmi, GlobalDecl, SuiteNmiReport};
use crate::partition::{
    refine_myhill_nerode, ForwardOpTable, PartitionTable, RefinementOutcome, ReverseOpIndex,
};
use crate::sha256::Sha256;
use crate::types::{ClassId, Digest, EpochReceipt, EscalationAction, NodeId, OpId, ReportId, ScaledBits};

/// Global hash-consed kernel expression stored in Tier 1 `MerkleExprArena`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum GlobalExprNode {
    BVar { idx: u32 },
    FVar { tag: String },
    MVar { tag: String },
    Sort { univ: String },
    Const { name_hash: String, univs: Vec<String> },
    App { fn_node: NodeId, arg_node: NodeId },
    Lam { binder_type: NodeId, body: NodeId },
    ForallE { binder_type: NodeId, body: NodeId },
    LetE { ty: NodeId, value: NodeId, body: NodeId },
    LitNat { val: String },
    LitStr { val_hash: String },
    Proj { struct_hash: String, idx: u32, target: NodeId },
}

#[derive(Debug)]
pub enum MergeError {
    Io(io::Error),
    Json {
        module: String,
        file: &'static str,
        line: usize,
        err: JsonError,
    },
    UnknownKind {
        module: String,
        local_id: u32,
        kind: String,
    },
    DuplicateLocalNodeId {
        module: String,
        local_id: u32,
    },
    MissingChildNode {
        module: String,
        parent_local_id: u32,
        missing_child_id: u32,
    },
    CyclicExprShard {
        module: String,
        local_id: u32,
    },
    MissingProbeNode {
        module: String,
        op_id: u32,
        missing_local_id: u32,
    },
    MissingDeclNode {
        module: String,
        decl_hash: String,
        missing_local_id: u32,
    },
}

impl fmt::Display for MergeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "I/O error: {}", e),
            Self::Json {
                module,
                file,
                line,
                err,
            } => write!(f, "[{}/{}:{}] {}", module, file, line, err),
            Self::UnknownKind {
                module,
                local_id,
                kind,
            } => write!(f, "[{}] local node {} has unknown kind '{}'", module, local_id, kind),
            Self::DuplicateLocalNodeId { module, local_id } => {
                write!(f, "[{}] duplicate local node_id {}", module, local_id)
            }
            Self::MissingChildNode {
                module,
                parent_local_id,
                missing_child_id,
            } => write!(
                f,
                "[{}] local node {} references missing child {}",
                module, parent_local_id, missing_child_id
            ),
            Self::CyclicExprShard { module, local_id } => {
                write!(f, "[{}] cyclic Expr DAG detected at local node {}", module, local_id)
            }
            Self::MissingProbeNode {
                module,
                op_id,
                missing_local_id,
            } => write!(
                f,
                "[{}] probe op {} references missing local node {}",
                module, op_id, missing_local_id
            ),
            Self::MissingDeclNode {
                module,
                decl_hash,
                missing_local_id,
            } => write!(
                f,
                "[{}] decl '{}' references missing local node {}",
                module, decl_hash, missing_local_id
            ),
        }
    }
}

impl std::error::Error for MergeError {}

impl From<io::Error> for MergeError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

/// Tier 1 global content-addressed expression arena.
#[derive(Clone, Default, Debug)]
pub struct MerkleExprArena {
    pub nodes: Vec<GlobalExprNode>,
    pub digests: Vec<Digest>,
    pub reports: Vec<ReportId>,
    digest_to_id: HashMap<Digest, NodeId>,
    pub raw_nodes_ingested: u64,
    pub report_conflicts: u64,
}

impl MerkleExprArena {
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn digest_of(&self, id: NodeId) -> Digest {
        self.digests[id.0 as usize]
    }

    /// Computes an ingestion-order-invariant SHA-256 Merkle digest using child `Digest`s.
    pub fn compute_merkle_digest(&self, node: &GlobalExprNode) -> Digest {
        let mut h = Sha256::new();
        match node {
            GlobalExprNode::BVar { idx } => {
                h.update(b"aleph:expr:bvar");
                h.update_u32(*idx);
            }
            GlobalExprNode::FVar { tag } => {
                h.update(b"aleph:expr:fvar");
                h.update_u64(tag.len() as u64);
                h.update(tag.as_bytes());
            }
            GlobalExprNode::MVar { tag } => {
                h.update(b"aleph:expr:mvar");
                h.update_u64(tag.len() as u64);
                h.update(tag.as_bytes());
            }
            GlobalExprNode::Sort { univ } => {
                h.update(b"aleph:expr:sort");
                h.update_u64(univ.len() as u64);
                h.update(univ.as_bytes());
            }
            GlobalExprNode::Const { name_hash, univs } => {
                h.update(b"aleph:expr:const");
                h.update_u64(name_hash.len() as u64);
                h.update(name_hash.as_bytes());
                h.update_u64(univs.len() as u64);
                for u in univs {
                    h.update_u64(u.len() as u64);
                    h.update(u.as_bytes());
                }
            }
            GlobalExprNode::App { fn_node, arg_node } => {
                h.update(b"aleph:expr:app");
                h.update(&self.digest_of(*fn_node).0);
                h.update(&self.digest_of(*arg_node).0);
            }
            GlobalExprNode::Lam { binder_type, body } => {
                h.update(b"aleph:expr:lam");
                h.update(&self.digest_of(*binder_type).0);
                h.update(&self.digest_of(*body).0);
            }
            GlobalExprNode::ForallE { binder_type, body } => {
                h.update(b"aleph:expr:foralle");
                h.update(&self.digest_of(*binder_type).0);
                h.update(&self.digest_of(*body).0);
            }
            GlobalExprNode::LetE { ty, value, body } => {
                h.update(b"aleph:expr:lete");
                h.update(&self.digest_of(*ty).0);
                h.update(&self.digest_of(*value).0);
                h.update(&self.digest_of(*body).0);
            }
            GlobalExprNode::LitNat { val } => {
                h.update(b"aleph:expr:litnat");
                h.update_u64(val.len() as u64);
                h.update(val.as_bytes());
            }
            GlobalExprNode::LitStr { val_hash } => {
                h.update(b"aleph:expr:litstr");
                h.update_u64(val_hash.len() as u64);
                h.update(val_hash.as_bytes());
            }
            GlobalExprNode::Proj {
                struct_hash,
                idx,
                target,
            } => {
                h.update(b"aleph:expr:proj");
                h.update_u64(struct_hash.len() as u64);
                h.update(struct_hash.as_bytes());
                h.update_u32(*idx);
                h.update(&self.digest_of(*target).0);
            }
        }
        h.finalize()
    }

    pub fn intern(&mut self, node: GlobalExprNode, report: ReportId) -> NodeId {
        self.raw_nodes_ingested += 1;
        let digest = self.compute_merkle_digest(&node);

        if let Some(&existing_id) = self.digest_to_id.get(&digest) {
            let slot = existing_id.0 as usize;
            if self.reports[slot] != report {
                self.report_conflicts += 1;
                // Deterministic order-independent reconciliation: higher ReportId preserves isProp=true.
                if report.0 > self.reports[slot].0 {
                    self.reports[slot] = report;
                }
            }
            return existing_id;
        }

        let new_id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.digests.push(digest);
        self.reports.push(report);
        self.digest_to_id.insert(digest, new_id);
        new_id
    }
}

#[derive(Clone, Debug)]
enum RawKind {
    BVar { idx: u32 },
    FVar { tag: String },
    MVar { tag: String },
    Sort { univ: String },
    Const { name_hash: String, univs: Vec<String> },
    App { fn_local: u32, arg_local: u32 },
    Lam { dom_local: u32, body_local: u32 },
    ForallE { dom_local: u32, body_local: u32 },
    LetE { ty_local: u32, val_local: u32, body_local: u32 },
    LitNat { val: String },
    LitStr { val_hash: String },
    Proj { struct_hash: String, idx: u32, target_local: u32 },
}

impl RawKind {
    fn children(&self) -> Vec<u32> {
        match self {
            Self::App {
                fn_local,
                arg_local,
            } => vec![*fn_local, *arg_local],
            Self::Lam {
                dom_local,
                body_local,
            }
            | Self::ForallE {
                dom_local,
                body_local,
            } => vec![*dom_local, *body_local],
            Self::LetE {
                ty_local,
                val_local,
                body_local,
            } => vec![*ty_local, *val_local, *body_local],
            Self::Proj { target_local, .. } => vec![*target_local],
            _ => Vec::new(),
        }
    }
}

#[derive(Clone, Debug)]
struct RawShardNode {
    local_id: u32,
    report_id: ReportId,
    kind: RawKind,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct ShardIngestStats {
    pub raw_nodes: usize,
    pub new_global_nodes: usize,
    pub probes_ingested: usize,
    pub decls_ingested: usize,
}

/// Complete Tier 1 + Tier 2 + Tier 4 merged benchmark result.
#[derive(Clone, Debug)]
pub struct MergedBenchmarkResult {
    pub shards_merged: usize,
    pub raw_nodes_ingested: u64,
    pub unique_global_nodes: usize,
    pub report_conflicts: u64,
    pub probe_conflicts: u64,
    pub refinement: RefinementOutcome,
    pub partition_root: Digest,
    pub mdl_raw_memorization: MdlBreakdown,
    pub mdl_refined_quotient: MdlBreakdown,
    pub mdl_savings_bps: i64,
    pub epoch_receipt: EpochReceipt,
    pub nmi_report: SuiteNmiReport,
}

/// Tier 1 streaming shard merger driving Tier 2 Valmari refinement and Tier 4 scoring.
#[derive(Clone, Default, Debug)]
pub struct ShardMerger {
    pub arena: MerkleExprArena,
    pub op_transitions: BTreeMap<OpId, HashMap<NodeId, NodeId>>,
    pub decls: Vec<GlobalDecl>,
    pub shards_merged: usize,
    pub probe_conflicts: u64,
}

impl ShardMerger {
    pub fn new() -> Self {
        Self::default()
    }

    /// Ingests a single module directory produced by `AlephHarvester.lean`.
    pub fn ingest_shard_dir(
        &mut self,
        module_name: &str,
        dir: &Path,
    ) -> Result<ShardIngestStats, MergeError> {
        let nodes_f = BufReader::new(File::open(dir.join("nodes.jsonl"))?);
        let probes_f = BufReader::new(File::open(dir.join("probes.jsonl"))?);
        let decls_f = BufReader::new(File::open(dir.join("decls.jsonl"))?);
        self.ingest_shard_readers(module_name, nodes_f, probes_f, decls_f)
    }

    /// Ingests one module shard from arbitrary `BufRead` streams (disk or in-memory).
    pub fn ingest_shard_readers<RN: BufRead, RP: BufRead, RD: BufRead>(
        &mut self,
        module_name: &str,
        nodes_reader: RN,
        probes_reader: RP,
        decls_reader: RD,
    ) -> Result<ShardIngestStats, MergeError> {
        let nodes_before = self.arena.len();

        // 1. Parse raw shard nodes.
        let mut raw_nodes: BTreeMap<u32, RawShardNode> = BTreeMap::new();
        for (line_idx, line_res) in nodes_reader.lines().enumerate() {
            let line = line_res?;
            if line.trim().is_empty() {
                continue;
            }
            let val = parse_json_line(&line).map_err(|err| MergeError::Json {
                module: module_name.to_owned(),
                file: "nodes.jsonl",
                line: line_idx + 1,
                err,
            })?;
            let raw = decode_raw_node(module_name, line_idx + 1, &val)?;
            if raw_nodes.insert(raw.local_id, raw.clone()).is_some() {
                return Err(MergeError::DuplicateLocalNodeId {
                    module: module_name.to_owned(),
                    local_id: raw.local_id,
                });
            }
        }

        // 2. Iterative 3-color post-order DFS for guaranteed bottom-up Merkle hash-consing.
        let mut state: HashMap<u32, u8> = HashMap::with_capacity(raw_nodes.len());
        let mut local_to_global: HashMap<u32, NodeId> = HashMap::with_capacity(raw_nodes.len());
        let mut stack: Vec<(u32, bool)> = Vec::new();

        for &start_id in raw_nodes.keys() {
            if state.get(&start_id).copied().unwrap_or(0) != 0 {
                continue;
            }
            stack.push((start_id, false));

            while let Some((cur_id, post_order)) = stack.pop() {
                if post_order {
                    let raw = &raw_nodes[&cur_id];
                    let global_node = resolve_global_node(&raw.kind, &local_to_global);
                    let gid = self.arena.intern(global_node, raw.report_id);
                    local_to_global.insert(cur_id, gid);
                    state.insert(cur_id, 2);
                    continue;
                }

                match state.get(&cur_id).copied().unwrap_or(0) {
                    2 => continue,
                    1 => {
                        return Err(MergeError::CyclicExprShard {
                            module: module_name.to_owned(),
                            local_id: cur_id,
                        });
                    }
                    _ => {}
                }

                state.insert(cur_id, 1);
                stack.push((cur_id, true));

                let raw = &raw_nodes[&cur_id];
                for child_id in raw.kind.children() {
                    if !raw_nodes.contains_key(&child_id) {
                        return Err(MergeError::MissingChildNode {
                            module: module_name.to_owned(),
                            parent_local_id: cur_id,
                            missing_child_id: child_id,
                        });
                    }
                    match state.get(&child_id).copied().unwrap_or(0) {
                        0 => stack.push((child_id, false)),
                        1 => {
                            return Err(MergeError::CyclicExprShard {
                                module: module_name.to_owned(),
                                local_id: child_id,
                            });
                        }
                        _ => {}
                    }
                }
            }
        }

        // 3. Remap and merge operational probe traces into global transition maps.
        let mut probes_ingested = 0usize;
        for (line_idx, line_res) in probes_reader.lines().enumerate() {
            let line = line_res?;
            if line.trim().is_empty() {
                continue;
            }
            let val = parse_json_line(&line).map_err(|err| MergeError::Json {
                module: module_name.to_owned(),
                file: "probes.jsonl",
                line: line_idx + 1,
                err,
            })?;
            let op_u32 = val.get_field("op_id").and_then(JsonValue::as_u32).map_err(|err| {
                MergeError::Json {
                    module: module_name.to_owned(),
                    file: "probes.jsonl",
                    line: line_idx + 1,
                    err,
                }
            })?;
            let src_local = val
                .get_field("src_node")
                .and_then(JsonValue::as_u32)
                .map_err(|err| MergeError::Json {
                    module: module_name.to_owned(),
                    file: "probes.jsonl",
                    line: line_idx + 1,
                    err,
                })?;
            let dst_local = val
                .get_field("dst_node")
                .and_then(JsonValue::as_u32)
                .map_err(|err| MergeError::Json {
                    module: module_name.to_owned(),
                    file: "probes.jsonl",
                    line: line_idx + 1,
                    err,
                })?;

            let src_global = *local_to_global.get(&src_local).ok_or_else(|| {
                MergeError::MissingProbeNode {
                    module: module_name.to_owned(),
                    op_id: op_u32,
                    missing_local_id: src_local,
                }
            })?;
            let dst_global = *local_to_global.get(&dst_local).ok_or_else(|| {
                MergeError::MissingProbeNode {
                    module: module_name.to_owned(),
                    op_id: op_u32,
                    missing_local_id: dst_local,
                }
            })?;

            let entry = self
                .op_transitions
                .entry(OpId(op_u32))
                .or_default();
            if let Some(&existing_dst) = entry.get(&src_global) {
                if existing_dst != dst_global {
                    self.probe_conflicts += 1;
                    // Order-independent deterministic conflict resolution via Merkle digest.
                    if self.arena.digest_of(dst_global) < self.arena.digest_of(existing_dst) {
                        entry.insert(src_global, dst_global);
                    }
                }
            } else {
                entry.insert(src_global, dst_global);
            }
            probes_ingested += 1;
        }

        // 4. Remap quarantined declaration metadata for Tier 4 NMI evaluation.
        let mut decls_ingested = 0usize;
        for (line_idx, line_res) in decls_reader.lines().enumerate() {
            let line = line_res?;
            if line.trim().is_empty() {
                continue;
            }
            let val = parse_json_line(&line).map_err(|err| MergeError::Json {
                module: module_name.to_owned(),
                file: "decls.jsonl",
                line: line_idx + 1,
                err,
            })?;
            let wrap = |err: JsonError| MergeError::Json {
                module: module_name.to_owned(),
                file: "decls.jsonl",
                line: line_idx + 1,
                err,
            };

            let decl_hash = val
                .get_field("decl_hash")
                .and_then(JsonValue::as_str)
                .map_err(wrap)?
                .to_owned();
            let gold_label = val
                .get_field("gold_label")
                .and_then(JsonValue::as_opt_str)
                .map_err(wrap)?
                .map(str::to_owned);
            let kind = val
                .get_field("kind")
                .and_then(JsonValue::as_str)
                .map_err(wrap)?
                .to_owned();
            let type_local = val
                .get_field("type_node")
                .and_then(JsonValue::as_u32)
                .map_err(wrap)?;
            let value_local = val
                .get_field("value_node")
                .and_then(JsonValue::as_opt_u32)
                .map_err(wrap)?;

            let type_node = *local_to_global.get(&type_local).ok_or_else(|| {
                MergeError::MissingDeclNode {
                    module: module_name.to_owned(),
                    decl_hash: decl_hash.clone(),
                    missing_local_id: type_local,
                }
            })?;
            let value_node = match value_local {
                Some(vl) => Some(*local_to_global.get(&vl).ok_or_else(|| {
                    MergeError::MissingDeclNode {
                        module: module_name.to_owned(),
                        decl_hash: decl_hash.clone(),
                        missing_local_id: vl,
                    }
                })?),
                None => None,
            };

            self.decls.push(GlobalDecl {
                module: module_name.to_owned(),
                decl_hash,
                gold_label,
                kind,
                type_node,
                value_node,
            });
            decls_ingested += 1;
        }

        self.shards_merged += 1;
        Ok(ShardIngestStats {
            raw_nodes: raw_nodes.len(),
            new_global_nodes: self.arena.len() - nodes_before,
            probes_ingested,
            decls_ingested,
        })
    }

    /// Builds global CSR transition graphs, executes Tier 2 Valmari Myhill-Nerode
    /// refinement, scores exact MDL compression via Tier 4 `MdlArbiter`, and computes
    /// Suite B/C NMI against quarantined `gold_label`s.
    pub fn build_and_refine(
        &self,
        arbiter: &mut MdlArbiter,
    ) -> (PartitionTable, MergedBenchmarkResult) {
        let num_nodes = self.arena.len();
        let mut partition = PartitionTable::from_reports(&self.arena.reports);

        let mut forward_ops = Vec::with_capacity(self.op_transitions.len());
        let mut reverse_ops = Vec::with_capacity(self.op_transitions.len());
        let mut defined_raw_per_op = Vec::with_capacity(self.op_transitions.len());

        for (&op_id, map) in &self.op_transitions {
            let mut targets = vec![None; num_nodes];
            for (&src, &dst) in map {
                targets[src.0 as usize] = Some(dst);
            }
            defined_raw_per_op.push(map.len() as u64);
            let fwd = ForwardOpTable::new(op_id, targets);
            let rev = ReverseOpIndex::from_forward(&fwd);
            forward_ops.push(fwd);
            reverse_ops.push(rev);
        }

        let refinement = refine_myhill_nerode(&mut partition, &forward_ops, &reverse_ops);
        let partition_root = partition.merkle_root();

        let active_reports: u64 = self
            .arena
            .reports
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
            .len()
            .max(1) as u64;

        // Verify congruence on every operation and collect exact quotient domain sizes.
        let mut defined_quot_per_op = Vec::with_capacity(forward_ops.len());
        let mut hard_obstructions = 0u64;
        for fwd in &forward_ops {
            match partition.verify_congruence(fwd) {
                Ok(dom) => defined_quot_per_op.push(dom),
                Err(_) => {
                    hard_obstructions += 1;
                    defined_quot_per_op.push(0);
                }
            }
        }

        // Baseline 1: Raw memorization (Q = X, all singleton classes).
        let raw_class_sizes = vec![1u32; num_nodes];
        let mdl_raw_memorization = score_presentation(
            &raw_class_sizes,
            active_reports,
            &defined_raw_per_op,
            ScaledBits::ZERO,
            0,
            0,
            FiberMode::PureOperational,
        );

        // Discovered Myhill-Nerode quotient.
        let quot_class_sizes = partition.class_sizes();
        let mdl_refined_quotient = score_presentation(
            &quot_class_sizes,
            active_reports,
            &defined_quot_per_op,
            ScaledBits::ZERO,
            hard_obstructions,
            0,
            FiberMode::PureOperational,
        );

        let mdl_savings_bps = if mdl_raw_memorization.total_bits.0 == 0 {
            0
        } else {
            let raw = mdl_raw_memorization.total_bits.0 as i128;
            let quot = mdl_refined_quotient.total_bits.0 as i128;
            (((raw - quot) * 10_000) / raw) as i64
        };

        let witness_digests: Vec<Digest> = refinement.witnesses.iter().map(|w| w.digest()).collect();
        let class_growth = refinement
            .final_classes
            .saturating_sub(refinement.initial_classes) as u32;

        let candidate = MdlCandidate {
            label: "myhill_nerode_global_quotient".into(),
            action: EscalationAction::PartitionSplit {
                splitter_class: ClassId(0),
                op: forward_ops.first().map_or(OpId(0), |f| f.op),
            },
            hard_obstructions,
            mdl: mdl_refined_quotient,
            class_growth,
            partition_merkle_root: partition_root,
            forcing_witnesses: witness_digests,
        };

        let epoch_receipt = arbiter.select_and_commit(
            mdl_raw_memorization.total_bits,
            partition_root,
            &[candidate],
        );

        let nmi_report = evaluate_suite_nmi(&partition, &self.decls);

        let result = MergedBenchmarkResult {
            shards_merged: self.shards_merged,
            raw_nodes_ingested: self.arena.raw_nodes_ingested,
            unique_global_nodes: num_nodes,
            report_conflicts: self.arena.report_conflicts,
            probe_conflicts: self.probe_conflicts,
            refinement,
            partition_root,
            mdl_raw_memorization,
            mdl_refined_quotient,
            mdl_savings_bps,
            epoch_receipt,
            nmi_report,
        };

        (partition, result)
    }
}

fn decode_raw_node(
    module: &str,
    line: usize,
    val: &JsonValue,
) -> Result<RawShardNode, MergeError> {
    let wrap = |err: JsonError| MergeError::Json {
        module: module.to_owned(),
        file: "nodes.jsonl",
        line,
        err,
    };

    let local_id = val.get_field("node_id").and_then(JsonValue::as_u32).map_err(wrap)?;
    let report_id = ReportId(
        val.get_field("report_id")
            .and_then(JsonValue::as_u32)
            .map_err(wrap)?,
    );
    let kind_str = val.get_field("kind").and_then(JsonValue::as_str).map_err(wrap)?;

    let kind = match kind_str {
        "BVar" => RawKind::BVar {
            idx: val.get_field("idx").and_then(JsonValue::as_u32).map_err(wrap)?,
        },
        "FVar" => RawKind::FVar {
            tag: val.get_field("tag").and_then(JsonValue::as_str).map_err(wrap)?.to_owned(),
        },
        "MVar" => RawKind::MVar {
            tag: val.get_field("tag").and_then(JsonValue::as_str).map_err(wrap)?.to_owned(),
        },
        "Sort" => RawKind::Sort {
            univ: val.get_field("univ").and_then(JsonValue::as_str).map_err(wrap)?.to_owned(),
        },
        "Const" => RawKind::Const {
            name_hash: val
                .get_field("name_hash")
                .and_then(JsonValue::as_str)
                .map_err(wrap)?
                .to_owned(),
            univs: val
                .get_field("univs")
                .and_then(JsonValue::as_str_array)
                .map_err(wrap)?,
        },
        "App" => RawKind::App {
            fn_local: val.get_field("fn_node").and_then(JsonValue::as_u32).map_err(wrap)?,
            arg_local: val.get_field("arg_node").and_then(JsonValue::as_u32).map_err(wrap)?,
        },
        "Lam" => RawKind::Lam {
            dom_local: val
                .get_field("binder_type")
                .and_then(JsonValue::as_u32)
                .map_err(wrap)?,
            body_local: val.get_field("body").and_then(JsonValue::as_u32).map_err(wrap)?,
        },
        "ForallE" => RawKind::ForallE {
            dom_local: val
                .get_field("binder_type")
                .and_then(JsonValue::as_u32)
                .map_err(wrap)?,
            body_local: val.get_field("body").and_then(JsonValue::as_u32).map_err(wrap)?,
        },
        "LetE" => RawKind::LetE {
            ty_local: val.get_field("ty").and_then(JsonValue::as_u32).map_err(wrap)?,
            val_local: val.get_field("value").and_then(JsonValue::as_u32).map_err(wrap)?,
            body_local: val.get_field("body").and_then(JsonValue::as_u32).map_err(wrap)?,
        },
        "LitNat" => RawKind::LitNat {
            val: val
                .get_field("val")
                .and_then(JsonValue::as_number_str)
                .map_err(wrap)?
                .to_owned(),
        },
        "LitStr" => RawKind::LitStr {
            val_hash: val
                .get_field("val_hash")
                .and_then(JsonValue::as_str)
                .map_err(wrap)?
                .to_owned(),
        },
        "Proj" => RawKind::Proj {
            struct_hash: val
                .get_field("struct_hash")
                .and_then(JsonValue::as_str)
                .map_err(wrap)?
                .to_owned(),
            idx: val.get_field("idx").and_then(JsonValue::as_u32).map_err(wrap)?,
            target_local: val.get_field("target").and_then(JsonValue::as_u32).map_err(wrap)?,
        },
        other => {
            return Err(MergeError::UnknownKind {
                module: module.to_owned(),
                local_id,
                kind: other.to_owned(),
            });
        }
    };

    Ok(RawShardNode {
        local_id,
        report_id,
        kind,
    })
}

fn resolve_global_node(kind: &RawKind, map: &HashMap<u32, NodeId>) -> GlobalExprNode {
    match kind {
        RawKind::BVar { idx } => GlobalExprNode::BVar { idx: *idx },
        RawKind::FVar { tag } => GlobalExprNode::FVar { tag: tag.clone() },
        RawKind::MVar { tag } => GlobalExprNode::MVar { tag: tag.clone() },
        RawKind::Sort { univ } => GlobalExprNode::Sort { univ: univ.clone() },
        RawKind::Const { name_hash, univs } => GlobalExprNode::Const {
            name_hash: name_hash.clone(),
            univs: univs.clone(),
        },
        RawKind::App {
            fn_local,
            arg_local,
        } => GlobalExprNode::App {
            fn_node: map[fn_local],
            arg_node: map[arg_local],
        },
        RawKind::Lam {
            dom_local,
            body_local,
        } => GlobalExprNode::Lam {
            binder_type: map[dom_local],
            body: map[body_local],
        },
        RawKind::ForallE {
            dom_local,
            body_local,
        } => GlobalExprNode::ForallE {
            binder_type: map[dom_local],
            body: map[body_local],
        },
        RawKind::LetE {
            ty_local,
            val_local,
            body_local,
        } => GlobalExprNode::LetE {
            ty: map[ty_local],
            value: map[val_local],
            body: map[body_local],
        },
        RawKind::LitNat { val } => GlobalExprNode::LitNat { val: val.clone() },
        RawKind::LitStr { val_hash } => GlobalExprNode::LitStr {
            val_hash: val_hash.clone(),
        },
        RawKind::Proj {
            struct_hash,
            idx,
            target_local,
        } => GlobalExprNode::Proj {
            struct_hash: struct_hash.clone(),
            idx: *idx,
            target: map[target_local],
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nmi::compute_nmi_metrics;

    #[test]
    fn test_exact_integer_nmi_bps() {
        let perfect = [
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Filter", ClassId(1)),
            ("Filter", ClassId(1)),
            ("Filter", ClassId(1)),
            ("Filter", ClassId(1)),
        ];
        assert_eq!(compute_nmi_metrics(&perfect).nmi_bps, 10_000);

        let collapsed = [
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Filter", ClassId(0)),
            ("Filter", ClassId(0)),
        ];
        assert_eq!(compute_nmi_metrics(&collapsed).nmi_bps, 0);

        // Over-split: Monoid -> {0, 1}, Filter -> {2, 3} => exact 2/3 = 6667 bps.
        let oversplit = [
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(1)),
            ("Monoid", ClassId(1)),
            ("Filter", ClassId(2)),
            ("Filter", ClassId(2)),
            ("Filter", ClassId(3)),
            ("Filter", ClassId(3)),
        ];
        assert_eq!(compute_nmi_metrics(&oversplit).nmi_bps, 6_667);

        // 1 misclassified out of 10 => exact 6190 bps.
        let noisy = [
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Monoid", ClassId(0)),
            ("Filter", ClassId(1)),
            ("Filter", ClassId(1)),
            ("Filter", ClassId(1)),
            ("Filter", ClassId(1)),
            ("Filter", ClassId(0)),
        ];
        assert_eq!(compute_nmi_metrics(&noisy).nmi_bps, 6_190);
    }

    #[test]
    fn test_cycle_detection_rejects_corrupt_shard() {
        let bad_nodes = concat!(
            "{\"node_id\":0,\"report_id\":10,\"kind\":\"App\",\"fn_node\":1,\"arg_node\":1}\n",
            "{\"node_id\":1,\"report_id\":10,\"kind\":\"App\",\"fn_node\":0,\"arg_node\":0}\n"
        );
        let mut merger = ShardMerger::new();
        let err = merger
            .ingest_shard_readers("Corrupt.Mod", bad_nodes.as_bytes(), &[][..], &[][..])
            .expect_err("cyclic shard must fail");
        assert!(matches!(err, MergeError::CyclicExprShard { .. }));
    }

    #[test]
    fn test_multi_shard_merkle_dedup_and_suite_bc_unification() {
        // Shard 1 (Topology): contains out-of-order nodes (parent before child),
        // 2 ablated Filter decls (nhds, ContinuousAt) and 2 ablated Monoid decls.
        // At Epoch 0, ALL 4 decl types share report_id=10 (App, non-Prop) -> NMI = 0.
        // Operational probes:
        //   OpId(0) infer_type sends Filter decls -> Sort(u1) (report_id=6),
        //                      sends Monoid decls -> Sort(u0) (report_id=7).
        //   OpId(1) whnf collapses both Topology & MeasureTheory Filter terms to the
        //           shared ablated set-family normal form.
        let shard_topo_nodes = concat!(
            // Parent listed BEFORE children to verify bottom-up topological sorting!
            "{\"node_id\":10,\"report_id\":10,\"kind\":\"App\",\"fn_node\":2,\"arg_node\":0}\n",
            "{\"node_id\":11,\"report_id\":10,\"kind\":\"App\",\"fn_node\":3,\"arg_node\":0}\n",
            "{\"node_id\":12,\"report_id\":10,\"kind\":\"App\",\"fn_node\":4,\"arg_node\":1}\n",
            "{\"node_id\":13,\"report_id\":10,\"kind\":\"App\",\"fn_node\":5,\"arg_node\":1}\n",
            "{\"node_id\":0,\"report_id\":6,\"kind\":\"Sort\",\"univ\":\"u0\"}\n",
            "{\"node_id\":1,\"report_id\":7,\"kind\":\"Sort\",\"univ\":\"u1\"}\n",
            "{\"node_id\":2,\"report_id\":8,\"kind\":\"Const\",\"name_hash\":\"anon_nhds\",\"univs\":[\"u0\"]}\n",
            "{\"node_id\":3,\"report_id\":8,\"kind\":\"Const\",\"name_hash\":\"anon_cont\",\"univs\":[\"u0\"]}\n",
            "{\"node_id\":4,\"report_id\":8,\"kind\":\"Const\",\"name_hash\":\"anon_mul\",\"univs\":[\"u0\"]}\n",
            "{\"node_id\":5,\"report_id\":8,\"kind\":\"Const\",\"name_hash\":\"anon_add\",\"univs\":[\"u0\"]}\n"
        );
        let shard_topo_probes = concat!(
            // OpId 0 (infer_type): Filter terms -> Sort(u1) [1], Monoid terms -> Sort(u0) [0]
            "{\"op_id\":0,\"src_node\":10,\"dst_node\":1}\n",
            "{\"op_id\":0,\"src_node\":11,\"dst_node\":1}\n",
            "{\"op_id\":0,\"src_node\":12,\"dst_node\":0}\n",
            "{\"op_id\":0,\"src_node\":13,\"dst_node\":0}\n"
        );
        let shard_topo_decls = concat!(
            "{\"decl_hash\":\"anon_d1\",\"gold_label\":\"Filter\",\"kind\":\"defn\",\"type_node\":10,\"value_node\":null}\n",
            "{\"decl_hash\":\"anon_d2\",\"gold_label\":\"Filter\",\"kind\":\"defn\",\"type_node\":11,\"value_node\":null}\n",
            "{\"decl_hash\":\"anon_d3\",\"gold_label\":\"Monoid\",\"kind\":\"defn\",\"type_node\":12,\"value_node\":null}\n",
            "{\"decl_hash\":\"anon_d4\",\"gold_label\":\"Monoid\",\"kind\":\"defn\",\"type_node\":13,\"value_node\":null}\n"
        );

        // Shard 2 (MeasureTheory): reuses Sort(u0), Sort(u1) with DIFFERENT local IDs (90, 91)
        // plus 2 MeasureTheory Filter decls (ae, Tendsto) and 2 Monoid decls.
        let shard_meas_nodes = concat!(
            "{\"node_id\":90,\"report_id\":6,\"kind\":\"Sort\",\"univ\":\"u0\"}\n",
            "{\"node_id\":91,\"report_id\":7,\"kind\":\"Sort\",\"univ\":\"u1\"}\n",
            "{\"node_id\":92,\"report_id\":8,\"kind\":\"Const\",\"name_hash\":\"anon_ae\",\"univs\":[\"u0\"]}\n",
            "{\"node_id\":93,\"report_id\":8,\"kind\":\"Const\",\"name_hash\":\"anon_tendsto\",\"univs\":[\"u0\"]}\n",
            "{\"node_id\":94,\"report_id\":8,\"kind\":\"Const\",\"name_hash\":\"anon_mul\",\"univs\":[\"u0\"]}\n",
            "{\"node_id\":95,\"report_id\":10,\"kind\":\"App\",\"fn_node\":92,\"arg_node\":90}\n",
            "{\"node_id\":96,\"report_id\":10,\"kind\":\"App\",\"fn_node\":93,\"arg_node\":90}\n",
            "{\"node_id\":97,\"report_id\":10,\"kind\":\"App\",\"fn_node\":94,\"arg_node\":91}\n"
        );
        let shard_meas_probes = concat!(
            "{\"op_id\":0,\"src_node\":95,\"dst_node\":91}\n",
            "{\"op_id\":0,\"src_node\":96,\"dst_node\":91}\n",
            "{\"op_id\":0,\"src_node\":97,\"dst_node\":90}\n"
        );
        let shard_meas_decls = concat!(
            "{\"decl_hash\":\"anon_d5\",\"gold_label\":\"Filter\",\"kind\":\"defn\",\"type_node\":95,\"value_node\":null}\n",
            "{\"decl_hash\":\"anon_d6\",\"gold_label\":\"Filter\",\"kind\":\"defn\",\"type_node\":96,\"value_node\":null}\n",
            "{\"decl_hash\":\"anon_d7\",\"gold_label\":\"Monoid\",\"kind\":\"defn\",\"type_node\":97,\"value_node\":null}\n"
        );

        // Run A-then-B
        let mut merger_ab = ShardMerger::new();
        let st1 = merger_ab
            .ingest_shard_readers(
                "Mathlib.Topology.ContinuousOn",
                shard_topo_nodes.as_bytes(),
                shard_topo_probes.as_bytes(),
                shard_topo_decls.as_bytes(),
            )
            .unwrap();
        let st2 = merger_ab
            .ingest_shard_readers(
                "Mathlib.MeasureTheory.Ae",
                shard_meas_nodes.as_bytes(),
                shard_meas_probes.as_bytes(),
                shard_meas_decls.as_bytes(),
            )
            .unwrap();

        // Cross-shard deduplication: Sort(u0), Sort(u1), Const(anon_mul), App(anon_mul, Sort(u1))
        // are ALL deduplicated across Topology and MeasureTheory (8 raw -> only 4 new global nodes)!
        assert_eq!(st1.raw_nodes, 10);
        assert_eq!(st1.new_global_nodes, 10);
        assert_eq!(st2.raw_nodes, 8);
        assert_eq!(st2.new_global_nodes, 4);

        let mut arbiter_ab = MdlArbiter::new();
        let (_part_ab, res_ab) = merger_ab.build_and_refine(&mut arbiter_ab);

        assert_eq!(res_ab.unique_global_nodes, 14);
        assert_eq!(res_ab.report_conflicts, 0);
        assert_eq!(res_ab.probe_conflicts, 0);

        // Epoch 0 had 4 classes; OpId(0) split report_id=10 into exact Filter vs Monoid classes -> 5 classes.
        assert_eq!(res_ab.refinement.initial_classes, 4);
        assert_eq!(res_ab.refinement.final_classes, 5);
        assert_eq!(res_ab.refinement.splits_performed, 1);

        // Exact Suite B & C NMI verification:
        // Topology Filter + MeasureTheory Filter unified into 1 class; Monoid into 1 class -> 10000 bps!
        assert_eq!(res_ab.nmi_report.labeled_metrics.nmi_bps, 10_000);
        assert_eq!(res_ab.nmi_report.filter_discovered_classes.len(), 1);
        assert_eq!(res_ab.nmi_report.monoid_discovered_classes.len(), 1);
        assert!(res_ab.nmi_report.filter_cross_module_unified);
        assert_eq!(res_ab.nmi_report.filter_modules_unified, 2);
        assert!(res_ab.nmi_report.suite_b_pass);
        assert!(res_ab.nmi_report.suite_c_pass);

        // Quotient strictly compresses raw memorization under exact MDL.
        assert!(res_ab.mdl_refined_quotient.total_bits < res_ab.mdl_raw_memorization.total_bits);
        assert!(res_ab.mdl_savings_bps > 0);

        // Order-invariance check: B-then-A must produce the exact same Merkle count & NMI!
        let mut merger_ba = ShardMerger::new();
        merger_ba
            .ingest_shard_readers(
                "Mathlib.MeasureTheory.Ae",
                shard_meas_nodes.as_bytes(),
                shard_meas_probes.as_bytes(),
                shard_meas_decls.as_bytes(),
            )
            .unwrap();
        merger_ba
            .ingest_shard_readers(
                "Mathlib.Topology.ContinuousOn",
                shard_topo_nodes.as_bytes(),
                shard_topo_probes.as_bytes(),
                shard_topo_decls.as_bytes(),
            )
            .unwrap();
        let mut arbiter_ba = MdlArbiter::new();
        let (_part_ba, res_ba) = merger_ba.build_and_refine(&mut arbiter_ba);

        assert_eq!(res_ba.unique_global_nodes, res_ab.unique_global_nodes);
        assert_eq!(res_ba.refinement.final_classes, res_ab.refinement.final_classes);
        assert_eq!(res_ba.nmi_report.labeled_metrics, res_ab.nmi_report.labeled_metrics);
        assert_eq!(res_ba.mdl_refined_quotient, res_ab.mdl_refined_quotient);
    }
}

```

---

## `src/bin/aleph_merge.rs`

CLI entrypoint that ingests a list of harvested shard directories and emits a deterministic JSON benchmark report.

```rust
#![forbid(unsafe_code)]

use std::env;
use std::path::PathBuf;
use std::process;

use aleph_ir::mdl::MdlArbiter;
use aleph_ir::shard_merger::ShardMerger;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("Usage: aleph_merge <shard_dir_1> [shard_dir_2 ...]");
        process::exit(1);
    }

    let mut merger = ShardMerger::new();
    for dir_str in &args {
        let dir = PathBuf::from(dir_str);
        let mod_name = dir
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(dir_str.as_str());
        if let Err(e) = merger.ingest_shard_dir(mod_name, &dir) {
            eprintln!("error ingesting '{}': {}", dir_str, e);
            process::exit(2);
        }
    }

    let mut arbiter = MdlArbiter::new();
    let (_partition, res) = merger.build_and_refine(&mut arbiter);

    println!(
        concat!(
            "{{\n",
            "  \"shards_merged\": {},\n",
            "  \"raw_nodes_ingested\": {},\n",
            "  \"unique_global_nodes\": {},\n",
            "  \"report_conflicts\": {},\n",
            "  \"probe_conflicts\": {},\n",
            "  \"initial_classes\": {},\n",
            "  \"final_classes\": {},\n",
            "  \"splits_performed\": {},\n",
            "  \"anti_memorization_ratio_bps\": {},\n",
            "  \"mdl_raw_q16\": {},\n",
            "  \"mdl_quotient_q16\": {},\n",
            "  \"mdl_savings_bps\": {},\n",
            "  \"labeled_nmi_bps\": {},\n",
            "  \"homogeneity_bps\": {},\n",
            "  \"completeness_bps\": {},\n",
            "  \"filter_modules_unified\": {},\n",
            "  \"suite_b_pass\": {},\n",
            "  \"suite_c_pass\": {},\n",
            "  \"partition_merkle_root\": \"{}\",\n",
            "  \"epoch_receipt_hash\": \"{}\"\n",
            "}}"
        ),
        res.shards_merged,
        res.raw_nodes_ingested,
        res.unique_global_nodes,
        res.report_conflicts,
        res.probe_conflicts,
        res.refinement.initial_classes,
        res.refinement.final_classes,
        res.refinement.splits_performed,
        res.nmi_report.anti_memorization_ratio_bps,
        res.mdl_raw_memorization.total_bits.0,
        res.mdl_refined_quotient.total_bits.0,
        res.mdl_savings_bps,
        res.nmi_report.labeled_metrics.nmi_bps,
        res.nmi_report.labeled_metrics.homogeneity_bps,
        res.nmi_report.labeled_metrics.completeness_bps,
        res.nmi_report.filter_modules_unified,
        res.nmi_report.suite_b_pass,
        res.nmi_report.suite_c_pass,
        res.partition_root.to_hex(),
        res.epoch_receipt.receipt_hash.to_hex(),
    );
}

```

---

## Running the End-to-End Pipeline

```bash
# 1. Verify all unit tests (Valmari, Z4, K3, Z2, Merkle dedup, Suite B/C NMI)
cargo test --release

# 2. Merge harvested shards and emit JSON benchmark scorecard
cargo run --release --bin aleph_merge -- \
  ./shards/suite_c/Mathlib.Topology.ContinuousOn \
  ./shards/suite_c/Mathlib.MeasureTheory.Ae

```

Below is a self-contained Lean 4 metaprogram (`AlephHarvester.lean`) implementing the **Tier 0 kernel harvester** and **`ablate_env` pass** for Suites B (`Monoid` hierarchy) and C (`Filter` unification). It operates directly on elaborated `.olean` `Lean.Environment` graphs via `lake env lean --run`, deduplicating de Bruijn– and universe-normalized `Expr` DAGs into JSONL shards consumable by the `aleph_ir` Rust crate.

> **Verification notice:** Lean 4 compilation is unavailable in this environment, so `lake env lean` has not been executed and no compilation receipt is claimed. The file uses standard `Lean.Environment`, `Lean.Expr`, `Lean.Meta`, and `Lean.Data.Json` APIs with zero `sorry`, `admit`, or custom axioms.

---

## 1. JSONL Shard Contract (Tier 0 to Rust Tier 1/2)

Each sharded module invocation emits four deterministic files into `--out <dir>/<module>/`:

| File | Schema (1 JSON object per line) | Consumer & Trust Boundary |
| --- | --- | --- |
| `nodes.jsonl` | `{"node_id": 42, "report_id": 7, "kind": "App", "fn_node": 10, "arg_node": 11}` | Tier 1 `ExprNode` arena + Tier 2 Epoch 0 `PartitionTable::from_reports` |
| `probes.jsonl` | `{"op_id": 1, "src_node": 42, "dst_node": 19}` | Tier 2 `ForwardOpTable` & `ReverseOpIndex::from_forward` |
| `decls.jsonl` | `{"decl_hash": "anon_...", "gold_label": "Filter", "kind": "defn", "type_node": 42, "value_node": 43}` | Tier 4 benchmark evaluator ONLY (NMI vs. gold Mathlib classes; blind to Tier 2) |
| `manifest.json` | Single JSON summary: module name, ablation suite, salt, node/edge counts, probe registry | Tier 4 Merkle shard ledger & zero-leakage import-cone verifier |

### Admitted Tier 0 Operational Probes ($\mathcal{T}$)

| `OpId` | Name | Domain Guard | Transition $T(e)$ |
| --- | --- | --- | --- |
| `0` | `infer_type` | Closed `Expr` (`!e.hasLooseBVars`) | `Meta.inferType e` (kernel type fiber) |
| `1` | `whnf` | Closed `Expr` | `Meta.whnf e` (weak-head reduction) |
| `2` | `app_fn` | `.app f a` | `f` |
| `3` | `app_arg` | `.app f a` | `a` |
| `4` | `binder_dom` | `.lam _ d _ _` / `.forallE _ d _ _` | `d` |
| `5` | `binder_body` | `.lam _ _ b _` / `.forallE _ _ b _` | `b` |
| `6` | `unfold_head` | Closed `Expr` | `Meta.unfoldDefinition? e` (1-step delta) |
| `7` | `eta_reduce` | `.lam _ _ (.app f (.bvar 0)) _` (`!f.hasLooseBVar 0`) | `f.lowerLooseBVars 1 1` |

---

## 2. `AlephHarvester.lean`

```lean
import Lean
import Std.Data.HashMap

open Lean Meta

namespace AlephHarvester

/-! ============================================================================
  1. DETERMINISTIC ANONYMIZATION & ABLATION SUITE CONFIGURATION
============================================================================ -/

/-- Deterministic 64-bit FNV-1a hash (salted per benchmark run to prevent name leakage). -/
def fnv1a64 (salt : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl
    (init := 0xcbf29ce484222325 ^^^ salt)
    fun h b => (h ^^^ b.toUInt64) * 0x100000001b3

def toHex64 (x : UInt64) : String :=
  let digits := "0123456789abcdef".toList.toArray
  Id.run do
    let mut out := ""
    for i in [0:16] do
      let shift := ((15 - i) * 4).toUInt64
      let nib := ((x >>> shift) &&& 0xf).toNat
      out := out.push digits[nib]!
    return out

inductive AblationSuite where
  | none
  | monoidHierarchy   -- Suite B: unfold Semigroup/Monoid/Group/Ring/Module
  | filterUnification -- Suite C: unfold Filter across Topology & MeasureTheory
  | both
  deriving BEq, Repr

def AblationSuite.toString : AblationSuite → String
  | .none              => "none"
  | .monoidHierarchy   => "monoid"
  | .filterUnification => "filter"
  | .both              => "both"

def AblationSuite.parse : String → Option AblationSuite
  | "none"   => some .none
  | "monoid" => some .monoidHierarchy
  | "filter" => some .filterUnification
  | "both"   => some .both
  | _        => Option.none

/-- Kernel logical primitives kept unmasked so operational probes stay well-typed. -/
def isKernelPrimitive (n : Name) : Bool :=
  match n with
  | ``Eq | ``HEq | ``And | ``Or | ``Not | ``Iff | ``Exists
  | ``True | ``False | ``PProd | ``Prod | ``PSigma | ``Sigma
  | ``Subtype | ``Nat | ``Int | ``Bool | ``Unit | ``PUnit | ``Empty | ``PEmpty => true
  | _ => false

/-- Suite B targets: algebraic hierarchy structures and overloaded operators. -/
def monoidTargetRoots : List String :=
  [ "Semigroup", "AddSemigroup", "MulOneClass", "AddZeroClass"
  , "Monoid", "AddMonoid", "CommMonoid", "AddCommMonoid"
  , "Group", "AddGroup", "CommGroup", "AddCommGroup"
  , "Ring", "CommRing", "Semiring", "Module"
  , "Mul", "HMul", "One", "Zero", "Add", "HAdd", "Inv", "Div", "Neg" ]

/-- Suite C targets: Filter abstraction spanning Topology, Order, and MeasureTheory. -/
def filterTargetRoots : List String :=
  [ "Filter", "nhds", "nhdsWithin", "Continuous", "ContinuousAt"
  , "ContinuousOn", "MeasureTheory.ae", "Tendsto" ]

def matchesRootList (roots : List String) (n : Name) : Bool :=
  let s := n.toString
  roots.any fun r =>
    s == r || s.startsWith (r ++ ".") || s.endsWith ("." ++ r)

def shouldAblateName (suite : AblationSuite) (n : Name) : Bool :=
  match suite with
  | .none              => false
  | .monoidHierarchy   => matchesRootList monoidTargetRoots n
  | .filterUnification => matchesRootList filterTargetRoots n
  | .both              =>
      matchesRootList monoidTargetRoots n || matchesRootList filterTargetRoots n

/-- Extracts pre-ablation gold class label for Tier 4 NMI evaluation ONLY. -/
def detectGoldLabel (cinfo : ConstantInfo) : Option String :=
  let s := cinfo.name.toString
  if matchesRootList filterTargetRoots cinfo.name then
    some "Filter"
  else if matchesRootList monoidTargetRoots cinfo.name then
    some "Monoid"
  else if s.containsSubstr "GaloisConnection" || s.containsSubstr "ClosureOperator" then
    some "Galois"
  else
    Option.none

def anonymizeName (salt : UInt64) (ablate : Bool) (n : Name) : String :=
  if !ablate then
    n.toString
  else if isKernelPrimitive n then
    n.toString
  else
    "anon_" ++ toHex64 (fnv1a64 salt n.toString)

/-! ============================================================================
  2. ABLATE_ENV PASS: FUELED DELTA-UNFOLDING, BETA/PROJ REDUCTION, STRIPPING
============================================================================ -/

structure AblateConfig where
  suite        : AblationSuite
  salt         : UInt64
  maxFuel      : Nat := 12
  maxExprNodes : Nat := 8192

structure AblatedDecl where
  origName  : Name
  declHash  : String
  goldLabel : Option String
  kindTag   : String
  typeExpr  : Expr
  valueExpr : Option Expr

/-- Canonicalizes universe parameters of a declaration to `u0, u1, ...`
    so alpha-equivalent universe polymorphism deduplicates identically. -/
def canonicalizeUnivParams (levelParams : List Name) (e : Expr) : Expr :=
  let fresh := (List.range levelParams.length).map fun i =>
    Level.param (Name.mkSimple s!"u{i}")
  e.instantiateLevelParams levelParams fresh

/-- Fueled structural unfolding pass for Suite B (`Monoid`) and Suite C (`Filter`).
    - Strips all `.mdata`.
    - Delta-unfolds targeted definitions/abbreviations and beta-reduces arguments.
    - Reduces `.proj` on ablated structures when applied to concrete constructors.
    - Never unfolds recursive definitions beyond `fuel`, preventing non-termination. -/
partial def ablateExprCore
    (cfg : AblateConfig)
    (fuel : Nat)
    (e : Expr)
    (cache : IO.Ref (Std.HashMap (Expr × Nat) Expr)) : MetaM Expr := do
  if cfg.suite == .none then
    return e
  if let some hit := (← cache.get)[(e, fuel)]? then
    return hit

  let res ← match e with
    | .mdata _ inner =>
        ablateExprCore cfg fuel inner cache

    | .proj structName idx s =>
        let s' ← ablateExprCore cfg fuel s cache
        let projExpr := Expr.proj structName idx s'
        if shouldAblateName cfg.suite structName && !s'.hasLooseBVars then
          match ← (try Meta.reduceProj? projExpr catch _ => pure Option.none) with
          | some reduced =>
              if fuel > 0 then ablateExprCore cfg (fuel - 1) reduced cache
              else pure reduced
          | Option.none => pure projExpr
        else
          pure projExpr

    | .app .. =>
        let fn := e.getAppFn
        let args := e.getAppArgs
        match fn with
        | .const declName us =>
            if fuel > 0 && shouldAblateName cfg.suite declName then
              let env ← getEnv
              match env.find? declName with
              | some (.defnInfo d) =>
                  -- Unfold non-recursive / bounded definition and beta-reduce applied args
                  if d.levelParams.length == us.length then
                    let inst := d.value.instantiateLevelParams d.levelParams us
                    let reduced := inst.beta args
                    ablateExprCore cfg (fuel - 1) reduced cache
                  else
                    let args' ← args.mapM fun a => ablateExprCore cfg fuel a cache
                    pure (mkAppN fn args')
              | _ =>
                  let args' ← args.mapM fun a => ablateExprCore cfg fuel a cache
                  pure (mkAppN fn args')
            else
              let args' ← args.mapM fun a => ablateExprCore cfg fuel a cache
              pure (mkAppN fn args')
        | _ =>
            let fn' ← ablateExprCore cfg fuel fn cache
            let args' ← args.mapM fun a => ablateExprCore cfg fuel a cache
            pure (fn'.beta args')

    | .const declName us =>
        if fuel > 0 && shouldAblateName cfg.suite declName then
          let env ← getEnv
          match env.find? declName with
          | some (.defnInfo d) =>
              if d.levelParams.length == us.length then
                let inst := d.value.instantiateLevelParams d.levelParams us
                ablateExprCore cfg (fuel - 1) inst cache
              else
                pure e
          | _ => pure e
        else
          pure e

    | .lam _ ty body _ =>
        let ty' ← ablateExprCore cfg fuel ty cache
        let body' ← ablateExprCore cfg fuel body cache
        -- Strip binder name and normalize BinderInfo to `.default`
        pure (.lam Name.anonymous ty' body' .default)

    | .forallE _ ty body _ =>
        let ty' ← ablateExprCore cfg fuel ty cache
        let body' ← ablateExprCore cfg fuel body cache
        pure (.forallE Name.anonymous ty' body' .default)

    | .letE _ ty val body nondep =>
        let ty' ← ablateExprCore cfg fuel ty cache
        let val' ← ablateExprCore cfg fuel val cache
        let body' ← ablateExprCore cfg fuel body cache
        -- Zeta-eliminate trivial non-dependent lets on ablated heads when fuel allows
        if fuel > 0 && (shouldAblateName cfg.suite val'.getAppFn.constName) then
          ablateExprCore cfg (fuel - 1) (body'.instantiate1 val') cache
        else
          pure (.letE Name.anonymous ty' val' body' nondep)

    | other => pure other

  cache.modify fun m => m.insert (e, fuel) res
  return res

def cinfoKindTag : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "defn"
  | .thmInfo _    => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"

/-- Runs `ablate_env` strictly over declarations defined in `targetModule`
    (avoiding redundant re-harvesting of transitive imports across 180k files). -/
def ablateEnv
    (cfg : AblateConfig)
    (targetModule : Name) : MetaM (Array AblatedDecl) := do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? targetModule
    | throwError s!"module '{targetModule}' is not loaded in the current Environment"

  let cache ← IO.mkRef (∅ : Std.HashMap (Expr × Nat) Expr)
  let mut out : Array AblatedDecl := #[]

  -- Collect deterministic sorted list of declarations belonging exclusively to `targetModule`
  let mut declNames : Array Name := #[]
  for (name, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some modIdx then
      if !name.isInternal then
        declNames := declNames.push name
  declNames := declNames.qsort fun a b => a.toString < b.toString

  let maskNames := cfg.suite != .none
  for name in declNames do
    if let some cinfo := env.find? name then
      let lps := cinfo.levelParams
      let rawType := canonicalizeUnivParams lps cinfo.type
      let ablatedType ← ablateExprCore cfg cfg.maxFuel rawType cache

      let ablatedVal ← match cinfo.value? with
        | some v =>
            let rawVal := canonicalizeUnivParams lps v
            let av ← ablateExprCore cfg cfg.maxFuel rawVal cache
            pure (some av)
        | Option.none => pure Option.none

      out := out.push {
        origName  := name
        declHash  := anonymizeName cfg.salt maskNames name
        goldLabel := detectGoldLabel cinfo
        kindTag   := cinfoKindTag cinfo
        typeExpr  := ablatedType
        valueExpr := ablatedVal
      }
  return out

/-! ============================================================================
  3. DE BRUIJN-NORMALIZED HASH-CONSING DAG INTERNER (TIER 1)
============================================================================ -/

/-- Structural hash-consing key. Child references are flat `Nat` NodeIds,
    making lookup O(1) per node and invariant under binder renaming and MData. -/
inductive CanonKey where
  | bvar    (idx : Nat)
  | fvar    (tag : String)
  | mvar    (tag : String)
  | sort    (univStr : String)
  | const   (nameHash : String) (univStrs : List String)
  | app     (fnNode : Nat) (argNode : Nat)
  | lam     (domNode : Nat) (bodyNode : Nat)
  | forallE (domNode : Nat) (bodyNode : Nat)
  | letE    (tyNode : Nat) (valNode : Nat) (bodyNode : Nat)
  | litNat  (val : Nat)
  | litStr  (valHash : String)
  | proj    (structHash : String) (idx : Nat) (targetNode : Nat)
  deriving BEq, Hashable

/-- Coarse Epoch 0 ReportId F(x) ∈ R:
    Separates syntactic head constructor + coarse sort class while deliberately
    forgetting constant identities and deep structure so Myhill-Nerode refines it. -/
def computeReportId (key : CanonKey) (isPropFlag : Bool) : Nat :=
  let baseTag : Nat := match key with
    | .bvar _       => 0
    | .fvar _       => 1
    | .mvar _       => 2
    | .sort _       => 3
    | .const _ _    => 4
    | .app _ _      => 5
    | .lam _ _      => 6
    | .forallE _ _  => 7
    | .letE _ _ _   => 8
    | .litNat _     => 9
    | .litStr _     => 10
    | .proj _ _ _   => 11
  baseTag * 2 + (if isPropFlag then 1 else 0)

structure NodeRecord where
  nodeId   : Nat
  reportId : Nat
  key      : CanonKey
  reprExpr : Expr  -- First closed/open Expr representative for Tier 0 probing

structure DagState where
  keyToId  : Std.HashMap CanonKey Nat := {}
  exprMemo : Std.HashMap Expr Nat := {}
  nodes    : Array NodeRecord := #[]

def normalizeLevelStr (u : Level) : String :=
  toString u.normalize

/-- Interns an elaborated (and optionally ablated) `Expr` into the Merkle DAG. -/
partial def internExpr
    (cfg : AblateConfig)
    (e : Expr)
    (stRef : IO.Ref DagState) : MetaM Nat := do
  let st ← stRef.get
  if let some id := st.exprMemo[e]? then
    return id

  let mask := cfg.suite != .none
  let key ← match e with
    | .mdata _ inner =>
        let id ← internExpr cfg inner stRef
        stRef.modify fun s => { s with exprMemo := s.exprMemo.insert e id }
        return id
    | .bvar idx => pure (.bvar idx)
    | .fvar fid => pure (.fvar (anonymizeName cfg.salt mask fid.name))
    | .mvar mid => pure (.mvar (anonymizeName cfg.salt mask mid.name))
    | .sort u   => pure (.sort (normalizeLevelStr u))
    | .const n us =>
        let nh := anonymizeName cfg.salt mask n
        let ustrs := us.map normalizeLevelStr
        pure (.const nh ustrs)
    | .app f a =>
        let fid ← internExpr cfg f stRef
        let aid ← internExpr cfg a stRef
        pure (.app fid aid)
    | .lam _ d b _ =>
        let did ← internExpr cfg d stRef
        let bid ← internExpr cfg b stRef
        pure (.lam did bid)
    | .forallE _ d b _ =>
        let did ← internExpr cfg d stRef
        let bid ← internExpr cfg b stRef
        pure (.forallE did bid)
    | .letE _ t v b _ =>
        let tid ← internExpr cfg t stRef
        let vid ← internExpr cfg v stRef
        let bid ← internExpr cfg b stRef
        pure (.letE tid vid bid)
    | .lit (.natVal n) => pure (.litNat n)
    | .lit (.strVal s) => pure (.litStr ("str_" ++ toHex64 (fnv1a64 cfg.salt s)))
    | .proj structName idx target =>
        -- Under ablation, erase targeted structure names completely (keep field index only)
        let sh :=
          if shouldAblateName cfg.suite structName then "abld_struct"
          else anonymizeName cfg.salt mask structName
        let tid ← internExpr cfg target stRef
        pure (.proj sh idx tid)

  let st2 ← stRef.get
  if let some existingId := st2.keyToId[key]? then
    stRef.modify fun s => { s with exprMemo := s.exprMemo.insert e existingId }
    return existingId

  -- Compute coarse Prop classification safely (closed expressions only)
  let isPropFlag ←
    if !e.hasLooseBVars then
      try Meta.isProp e catch _ => pure false
    else
      pure false

  let newId := st2.nodes.size
  let repId := computeReportId key isPropFlag
  let recObj : NodeRecord := {
    nodeId   := newId
    reportId := repId
    key      := key
    reprExpr := e
  }
  stRef.modify fun s => {
    keyToId  := s.keyToId.insert key newId
    exprMemo := s.exprMemo.insert e newId
    nodes    := s.nodes.push recObj
  }
  return newId

/-! ============================================================================
  4. OPERATIONAL PROBE TRACE EXTRACTOR (T ∈ 𝒯 -> probes.jsonl)
============================================================================ -/

structure ProbeEdge where
  opId    : Nat
  srcNode : Nat
  dstNode : Nat
  deriving BEq, Hashable

/-- Version-independent 1-step eta reduction: `(fun x => f x)` -> `f` when `x ∉ FV(f)`. -/
def etaReduceOnce (e : Expr) : Option Expr :=
  match e with
  | .lam _ _ (.app f (.bvar 0)) _ =>
      if !f.hasLooseBVar 0 then some (f.lowerLooseBVars 1 1) else Option.none
  | _ => Option.none

/-- Evaluates all 8 Tier 0 operational probes on the initial frontier of interned nodes.
    Note: new target nodes produced by `inferType`/`whnf`/`unfold` are interned into the
    same DAG so every `dstNode` is a valid `NodeId` for Rust `ForwardOpTable`. -/
def harvestProbes
    (cfg : AblateConfig)
    (stRef : IO.Ref DagState) : MetaM (Array ProbeEdge) := do
  let initialCount := (← stRef.get).nodes.size
  let ablateCache ← IO.mkRef (∅ : Std.HashMap (Expr × Nat) Expr)
  let mut edges : Array ProbeEdge := #[]

  for idx in [0:initialCount] do
    let recObj := (← stRef.get).nodes[idx]!
    let srcId := recObj.nodeId
    let e := recObj.reprExpr

    -- Structural partial projections (OpId 2, 3, 4, 5) directly from CanonKey
    match recObj.key with
    | .app fId aId =>
        edges := edges.push { opId := 2, srcNode := srcId, dstNode := fId }
        edges := edges.push { opId := 3, srcNode := srcId, dstNode := aId }
    | .lam dId bId | .forallE dId bId =>
        edges := edges.push { opId := 4, srcNode := srcId, dstNode := dId }
        edges := edges.push { opId := 5, srcNode := srcId, dstNode := bId }
    | _ => pure ()

    -- OpId 7: eta reduction (valid even with outer loose bvars)
    if let some etaRes := etaReduceOnce e then
      let dstId ← internExpr cfg etaRes stRef
      edges := edges.push { opId := 7, srcNode := srcId, dstNode := dstId }

    -- Kernel semantic probes (OpId 0, 1, 6): strictly guarded to closed expressions
    if !e.hasLooseBVars then
      -- OpId 0: infer_type
      if let some ty ← (try some <$> Meta.inferType e catch _ => pure Option.none) then
        let tyAbl ← ablateExprCore cfg cfg.maxFuel ty ablateCache
        let dstId ← internExpr cfg tyAbl stRef
        edges := edges.push { opId := 0, srcNode := srcId, dstNode := dstId }

      -- OpId 1: whnf
      if let some w ← (try some <$> Meta.whnf e catch _ => pure Option.none) then
        let wAbl ← ablateExprCore cfg cfg.maxFuel w ablateCache
        let dstId ← internExpr cfg wAbl stRef
        edges := edges.push { opId := 1, srcNode := srcId, dstNode := dstId }

      -- OpId 6: 1-step delta unfold of head constant
      if let some u ← (try Meta.unfoldDefinition? e catch _ => pure Option.none) then
        let uAbl ← ablateExprCore cfg cfg.maxFuel u ablateCache
        let dstId ← internExpr cfg uAbl stRef
        edges := edges.push { opId := 6, srcNode := srcId, dstNode := dstId }

  return edges

/-! ============================================================================
  5. JSONL SERIALIZATION & SHARD CLI ENTRYPOINT
============================================================================ -/

def nodeRecordToJson (r : NodeRecord) : Json :=
  let base : List (String × Json) := [
    ("node_id", toJson r.nodeId),
    ("report_id", toJson r.reportId)
  ]
  let body : List (String × Json) := match r.key with
    | .bvar i        => [("kind", "BVar"), ("idx", toJson i)]
    | .fvar t        => [("kind", "FVar"), ("tag", toJson t)]
    | .mvar t        => [("kind", "MVar"), ("tag", toJson t)]
    | .sort u        => [("kind", "Sort"), ("univ", toJson u)]
    | .const nh us   => [("kind", "Const"), ("name_hash", toJson nh), ("univs", toJson us)]
    | .app f a       => [("kind", "App"), ("fn_node", toJson f), ("arg_node", toJson a)]
    | .lam d b       => [("kind", "Lam"), ("binder_type", toJson d), ("body", toJson b)]
    | .forallE d b   => [("kind", "ForallE"), ("binder_type", toJson d), ("body", toJson b)]
    | .letE t v b    => [("kind", "LetE"), ("ty", toJson t), ("value", toJson v), ("body", toJson b)]
    | .litNat n      => [("kind", "LitNat"), ("val", toJson n)]
    | .litStr sh     => [("kind", "LitStr"), ("val_hash", toJson sh)]
    | .proj sh i tgt => [("kind", "Proj"), ("struct_hash", toJson sh), ("idx", toJson i), ("target", toJson tgt)]
  Json.mkObj (base ++ body)

def probeEdgeToJson (e : ProbeEdge) : Json :=
  Json.mkObj [
    ("op_id", toJson e.opId),
    ("src_node", toJson e.srcNode),
    ("dst_node", toJson e.dstNode)
  ]

def declRecordToJson
    (d : AblatedDecl) (tyId : Nat) (valId? : Option Nat) : Json :=
  Json.mkObj [
    ("decl_hash", toJson d.declHash),
    ("gold_label", match d.goldLabel with | some g => toJson g | Option.none => Json.null),
    ("kind", toJson d.kindTag),
    ("type_node", toJson tyId),
    ("value_node", match valId? with | some v => toJson v | Option.none => Json.null)
  ]

def runHarvestShard
    (targetModule : Name)
    (outDir : System.FilePath)
    (cfg : AblateConfig) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := targetModule }] {} (trustLevel := 0)

  let coreCtx : Core.Context := { fileName := "<aleph-harvester>", fileMap := default }
  let coreState : Core.State := { env := env }

  let ((decls, nodes, edges), _) ←
    (Meta.MetaM.run' do
      let ablated ← ablateEnv cfg targetModule
      let stRef ← IO.mkRef ({} : DagState)
      let mut declRows : Array (AblatedDecl × Nat × Option Nat) := #[]

      for d in ablated do
        let tyId ← internExpr cfg d.typeExpr stRef
        let valId? ← match d.valueExpr with
          | some ve => some <$> internExpr cfg ve stRef
          | Option.none => pure Option.none
        declRows := declRows.push (d, tyId, valId?)

      let probeEdges ← harvestProbes cfg stRef
      let finalNodes := (← stRef.get).nodes
      return (declRows, finalNodes, probeEdges)
    ).toIO coreCtx coreState

  IO.FS.createDirAll outDir

  let hNodes ← IO.FS.Handle.mk (outDir / "nodes.jsonl") .write
  for n in nodes do
    hNodes.putStrLn (nodeRecordToJson n).compress

  let hProbes ← IO.FS.Handle.mk (outDir / "probes.jsonl") .write
  for e in edges do
    hProbes.putStrLn (probeEdgeToJson e).compress

  let hDecls ← IO.FS.Handle.mk (outDir / "decls.jsonl") .write
  for (d, tyId, valId?) in decls do
    hDecls.putStrLn (declRecordToJson d tyId valId?).compress

  let manifest := Json.mkObj [
    ("module", toJson targetModule.toString),
    ("ablation_suite", toJson cfg.suite.toString),
    ("salt_hex", toJson (toHex64 cfg.salt)),
    ("max_fuel", toJson cfg.maxFuel),
    ("decl_count", toJson decls.size),
    ("node_count", toJson nodes.size),
    ("probe_edge_count", toJson edges.size),
    ("ops", Json.arr #[
      "infer_type", "whnf", "app_fn", "app_arg",
      "binder_dom", "binder_body", "unfold_head", "eta_reduce"
    ])
  ]
  IO.FS.writeFile (outDir / "manifest.json") (manifest.pretty ++ "\n")

end AlephHarvester

/-- CLI: `lake env lean --run AlephHarvester.lean <ModuleName> <OutDir> [none|monoid|filter|both] [salt_u64]` -/
def main (args : List String) : IO UInt32 := do
  match args with
  | modStr :: outStr :: rest =>
      let suiteStr := rest.getD 0 "none"
      let saltStr  := rest.getD 1 "1337"
      let some suite := AlephHarvester.AblationSuite.parse suiteStr
        | do
            IO.eprintln s!"invalid ablation suite '{suiteStr}' (expected: none|monoid|filter|both)"
            return 2
      let salt := saltStr.toNat?.map Nat.toUInt64 |>.getD 1337
      let modName := modStr.toName
      let cfg : AlephHarvester.AblateConfig := { suite := suite, salt := salt }
      AlephHarvester.runHarvestShard modName (System.FilePath.mk outStr) cfg
      return 0
  | _ =>
      IO.eprintln "Usage: lake env lean --run AlephHarvester.lean <ModuleName> <OutDir> [none|monoid|filter|both] [salt_u64]"
      return 1

```

---

## 3. Running Sharded Harvests Across 180,000 Files

Because `ablateEnv` filters strictly by `env.getModuleIdxFor? name == some modIdx`, sharding across 180,000 Lean modules avoids re-dumping `Init` or `Mathlib.Prelude` on every shard:

```bash
# Single-module Suite C (Filter) ablation shard
lake env lean --run AlephHarvester.lean \
  Mathlib.Topology.ContinuousOn \
  ./shards/suite_c/Mathlib.Topology.ContinuousOn \
  filter \
  948271

# Parallel fan-out across an import-cone isolated module manifest
xargs -P "$(nproc)" -I {} \
  lake env lean --run AlephHarvester.lean {} ./shards/suite_b/{} monoid 948271 \
  < train_modules_126k.txt

```

### Critical Invariants Preserved by This Harvester

1. **Zero Name Leakage into Tier 2:** When `suite != .none`, `anonymizeName` replaces every non-primitive constant with `anon_<fnv1a64>` and masks `.proj` structure names on ablated targets to `"abld_struct"`. `gold_label` is quarantined strictly in `decls.jsonl`.
2. **Alpha & Universe Normalization:** `canonicalizeUnivParams` renames universe parameters to `u0, u1, ...`, `Level.normalize` canonicalizes max/imax/succ expressions, and `internExpr` strips `.mdata`, binder names, and `BinderInfo`.
3. **Closed-Term Kernel Guard:** `Meta.inferType`, `Meta.whnf`, and `Meta.unfoldDefinition?` execute strictly when `!e.hasLooseBVars`, preventing panics on open binder bodies while still capturing structural projections (`OpId` 2–5) and eta-reduction (`OpId` 7) across every subterm.
4. **Global Cross-Shard Deduplication:** When Tier 1 ingests the 180,000 per-module `nodes.jsonl` shards in topological import order, each local `node_id` remaps via bottom-up SHA-256 hash-consing into a single global `NodeId` space before building the CSR `ReverseOpIndex`.

