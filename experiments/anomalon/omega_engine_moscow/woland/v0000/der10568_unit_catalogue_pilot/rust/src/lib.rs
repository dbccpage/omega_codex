#![forbid(unsafe_code)]

//! Hermetic zero-float pure-std verifier for `DER-10568` (`M17` derivation-unit
//! catalogue), `CW` node-band ranges, and transitive Lean 4 axiom purity.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;
use std::fs;
use std::path::Path;
use std::process::Command;

pub const CATALOGUE_EXPECTED_SHA256: &str =
    "d383e851190f0904dab69d6685054f0191804286e0efb25adec09cb94d646fdb";

pub const CLASSES: [&str; 6] = [
    "archive_administration",
    "derivation_candidate",
    "executable_evidence",
    "expository_context",
    "literature_scope",
    "model_contract",
];

pub const KNOWN_SOURCE_TYPES: [&str; 11] = [
    "docx", "ipynb", "json", "lean", "md", "pdf", "py", "rs", "tex", "txt", "zip",
];

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CatalogueError {
    Sha256Mismatch { expected: String, actual: String },
    FloatForbiddenInJson,
    JsonSyntax(String),
    SchemaViolation(String),
    UnsortedOrDuplicateGroup(String),
    DuplicateMemberId(String),
    InvalidUnitInvariant(String),
    SignalClassMismatch { group: String, signal: String, classification: String },
    HeaderCountMismatch(String),
    IdOutOfBand(String),
    ForbiddenLeanToken(String),
    DisallowedLeanAxiom(String),
    Io(String),
}

impl fmt::Display for CatalogueError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// FIPS 180-4 SHA-256 in pure std Rust.
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i128),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn as_obj(&self) -> Result<&[(String, JsonVal)], CatalogueError> {
        match self {
            JsonVal::Obj(entries) => Ok(entries),
            _ => Err(CatalogueError::SchemaViolation("expected JSON object".into())),
        }
    }

    pub fn field(&self, name: &str) -> Result<&JsonVal, CatalogueError> {
        for (k, v) in self.as_obj()? {
            if k == name {
                return Ok(v);
            }
        }
        Err(CatalogueError::SchemaViolation(format!("missing field '{name}'")))
    }

    pub fn as_str(&self) -> Result<&str, CatalogueError> {
        match self {
            JsonVal::Str(s) => Ok(s),
            _ => Err(CatalogueError::SchemaViolation("expected string".into())),
        }
    }

    pub fn as_i128(&self) -> Result<i128, CatalogueError> {
        match self {
            JsonVal::Int(v) => Ok(*v),
            _ => Err(CatalogueError::SchemaViolation("expected integer".into())),
        }
    }

    pub fn as_arr(&self) -> Result<&[JsonVal], CatalogueError> {
        match self {
            JsonVal::Arr(xs) => Ok(xs),
            _ => Err(CatalogueError::SchemaViolation("expected array".into())),
        }
    }
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && matches!(self.src[self.pos], b' ' | b'\t' | b'\n' | b'\r') {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.src.get(self.pos).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, CatalogueError> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => Ok(JsonVal::Str(self.parse_string()?)),
            Some(b't') => {
                if self.src[self.pos..].starts_with(b"true") {
                    self.pos += 4;
                    Ok(JsonVal::Bool(true))
                } else {
                    Err(CatalogueError::JsonSyntax("invalid literal".into()))
                }
            }
            Some(b'f') => {
                if self.src[self.pos..].starts_with(b"false") {
                    self.pos += 5;
                    Ok(JsonVal::Bool(false))
                } else {
                    Err(CatalogueError::JsonSyntax("invalid literal".into()))
                }
            }
            Some(b'n') => {
                if self.src[self.pos..].starts_with(b"null") {
                    self.pos += 4;
                    Ok(JsonVal::Null)
                } else {
                    Err(CatalogueError::JsonSyntax("invalid literal".into()))
                }
            }
            Some(b'-' | b'0'..=b'9') => self.parse_int(),
            other => Err(CatalogueError::JsonSyntax(format!("unexpected byte {other:?} at {}", self.pos))),
        }
    }

    fn parse_string(&mut self) -> Result<String, CatalogueError> {
        if self.src.get(self.pos) != Some(&b'"') {
            return Err(CatalogueError::JsonSyntax("expected '\"'".into()));
        }
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.src.len() && self.src[self.pos] != b'"' && self.src[self.pos] != b'\\' {
            if self.src[self.pos] < 0x20 {
                return Err(CatalogueError::JsonSyntax("unescaped control byte".into()));
            }
            self.pos += 1;
        }
        if self.pos < self.src.len() && self.src[self.pos] == b'"' {
            let s = std::str::from_utf8(&self.src[start..self.pos])
                .map_err(|_| CatalogueError::JsonSyntax("invalid utf8".into()))?
                .to_string();
            self.pos += 1;
            return Ok(s);
        }
        // Fallback slow path for escaped strings
        self.pos = start;
        let mut buf = Vec::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            match b {
                b'"' => {
                    return String::from_utf8(buf)
                        .map_err(|_| CatalogueError::JsonSyntax("invalid utf8".into()));
                }
                b'\\' => {
                    if self.pos >= self.src.len() {
                        return Err(CatalogueError::JsonSyntax("unterminated escape".into()));
                    }
                    let esc = self.src[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' | b'\\' | b'/' => buf.push(esc),
                        b'b' => buf.push(0x08),
                        b'f' => buf.push(0x0c),
                        b'n' => buf.push(b'\n'),
                        b'r' => buf.push(b'\r'),
                        b't' => buf.push(b'\t'),
                        b'u' => {
                            if self.pos + 4 > self.src.len() {
                                return Err(CatalogueError::JsonSyntax("bad \\u escape".into()));
                            }
                            let hex = std::str::from_utf8(&self.src[self.pos..self.pos + 4])
                                .map_err(|_| CatalogueError::JsonSyntax("bad \\u hex".into()))?;
                            let code = u16::from_str_radix(hex, 16)
                                .map_err(|_| CatalogueError::JsonSyntax("bad \\u hex".into()))?;
                            self.pos += 4;
                            let mut utf8 = [0u8; 4];
                            let ch = char::from_u32(code as u32)
                                .ok_or_else(|| CatalogueError::JsonSyntax("surrogate codepoint".into()))?;
                            buf.extend_from_slice(ch.encode_utf8(&mut utf8).as_bytes());
                        }
                        _ => return Err(CatalogueError::JsonSyntax("unknown escape".into())),
                    }
                }
                _ => buf.push(b),
            }
        }
        Err(CatalogueError::JsonSyntax("unterminated string".into()))
    }

    fn parse_int(&mut self) -> Result<JsonVal, CatalogueError> {
        let start = self.pos;
        if self.src[self.pos] == b'-' {
            self.pos += 1;
        }
        let digit_start = self.pos;
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos == digit_start {
            return Err(CatalogueError::JsonSyntax("missing integer digits".into()));
        }
        if self.pos < self.src.len() && matches!(self.src[self.pos], b'.' | b'e' | b'E') {
            return Err(CatalogueError::FloatForbiddenInJson);
        }
        let s = std::str::from_utf8(&self.src[start..self.pos])
            .map_err(|_| CatalogueError::JsonSyntax("bad number bytes".into()))?;
        let val = s
            .parse::<i128>()
            .map_err(|_| CatalogueError::JsonSyntax(format!("bad int '{s}'")))?;
        Ok(JsonVal::Int(val))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, CatalogueError> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                other => return Err(CatalogueError::JsonSyntax(format!("expected ',' or ']', got {other:?}"))),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, CatalogueError> {
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if self.peek() != Some(b':') {
                return Err(CatalogueError::JsonSyntax("expected ':'".into()));
            }
            self.pos += 1;
            let val = self.parse_val()?;
            entries.push((key, val));
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                other => return Err(CatalogueError::JsonSyntax(format!("expected ',' or '}}', got {other:?}"))),
            }
        }
    }
}

pub fn parse_json(bytes: &[u8]) -> Result<JsonVal, CatalogueError> {
    let mut parser = JsonParser { src: bytes, pos: 0 };
    let val = parser.parse_val()?;
    parser.skip_ws();
    if parser.pos != bytes.len() {
        return Err(CatalogueError::JsonSyntax(format!("trailing bytes at {}", parser.pos)));
    }
    Ok(val)
}

pub fn signal_for_class(classification: &str) -> Option<&'static str> {
    match classification {
        "archive_administration" => Some("administrative_or_release_language"),
        "derivation_candidate" => Some("theorem_like_or_compressed_result"),
        "executable_evidence" => Some("executable_or_empirical_evidence"),
        "expository_context" => Some("no_compressed_result_signal"),
        "literature_scope" => Some("external_or_comparative_source"),
        "model_contract" => Some("definition_or_scope_condition"),
        _ => None,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CatalogueCensus {
    pub sha256: String,
    pub byte_length: usize,
    pub schema_version: String,
    pub generated_from: String,
    pub total_groups: usize,
    pub total_members: usize,
    pub unique_member_ids: usize,
    pub counts_by_class: BTreeMap<String, usize>,
    pub unit_counts: BTreeMap<String, usize>,
    pub standalone_groups_by_class: BTreeMap<String, usize>,
    pub source_group_groups_by_class: BTreeMap<String, usize>,
    pub source_group_members_by_class: BTreeMap<String, usize>,
    pub prefix_counts: BTreeMap<String, usize>,
    pub single_member_source_groups_same_id: usize,
    pub single_member_source_groups_clause_id: usize,
    pub nonzero_graph_links: usize,
    pub source_types: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NaiveAssumptionDefect {
    pub assumption_id: String,
    pub claim: String,
    pub actual: String,
}

pub fn audit_catalogue_json(
    raw_bytes: &[u8],
    expected_sha256: Option<&str>,
) -> Result<CatalogueCensus, CatalogueError> {
    let actual_sha = sha256_hex(raw_bytes);
    if let Some(exp) = expected_sha256 {
        if actual_sha != exp {
            return Err(CatalogueError::Sha256Mismatch {
                expected: exp.to_string(),
                actual: actual_sha,
            });
        }
    }

    let root = parse_json(raw_bytes)?;
    let schema_version = root.field("schema_version")?.as_str()?.to_string();
    if schema_version != "1.1.0" {
        return Err(CatalogueError::SchemaViolation(format!("unexpected schema_version {schema_version}")));
    }
    let generated_from = root.field("generated_from")?.as_str()?.to_string();
    let counts_obj = root.field("counts")?;
    let unit_counts_obj = root.field("unit_counts")?;
    let groups = root.field("groups")?.as_arr()?;

    let mut counts_by_class = BTreeMap::new();
    let mut standalone_groups_by_class = BTreeMap::new();
    let mut source_group_groups_by_class = BTreeMap::new();
    let mut source_group_members_by_class = BTreeMap::new();
    for cls in CLASSES {
        counts_by_class.insert(cls.to_string(), 0);
        standalone_groups_by_class.insert(cls.to_string(), 0);
        source_group_groups_by_class.insert(cls.to_string(), 0);
        source_group_members_by_class.insert(cls.to_string(), 0);
    }
    let mut unit_counts = BTreeMap::new();
    unit_counts.insert("standalone".to_string(), 0);
    unit_counts.insert("source_group".to_string(), 0);

    let mut prefix_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut seen_member_ids = HashSet::with_capacity(30_000);
    let mut all_source_types = BTreeSet::new();
    let mut prev_group: Option<String> = None;
    let mut total_members = 0usize;
    let mut single_same = 0usize;
    let mut single_clause = 0usize;
    let mut nonzero_links = 0usize;

    for row in groups {
        let sg = row.field("source_group")?.as_str()?.to_string();
        if let Some(prev) = &prev_group {
            if &sg <= prev {
                return Err(CatalogueError::UnsortedOrDuplicateGroup(sg));
            }
        }
        prev_group = Some(sg.clone());

        let uk = row.field("unit_kind")?.as_str()?;
        if uk != "standalone" && uk != "source_group" {
            return Err(CatalogueError::InvalidUnitInvariant(format!("unknown unit_kind {uk}")));
        }
        let members_i = row.field("members")?.as_i128()?;
        if members_i < 1 {
            return Err(CatalogueError::InvalidUnitInvariant(format!("{sg}: members={members_i}")));
        }
        let members = members_i as usize;
        let member_arr = row.field("member_ids")?.as_arr()?;
        if member_arr.len() != members {
            return Err(CatalogueError::InvalidUnitInvariant(format!(
                "{sg}: members={members} != member_ids.len()={}",
                member_arr.len()
            )));
        }
        let mut prev_mid: Option<String> = None;
        let mut first_mid = String::new();
        for (idx, item) in member_arr.iter().enumerate() {
            let mid = item.as_str()?.to_string();
            if let Some(pm) = &prev_mid {
                if &mid <= pm {
                    return Err(CatalogueError::InvalidUnitInvariant(format!("{sg}: unsorted member_id {mid}")));
                }
            }
            if !seen_member_ids.insert(mid.clone()) {
                return Err(CatalogueError::DuplicateMemberId(mid));
            }
            let pref = mid.split('-').next().unwrap_or("").to_string();
            *prefix_counts.entry(pref).or_insert(0) += 1;
            if idx == 0 {
                first_mid = mid.clone();
            }
            prev_mid = Some(mid);
        }

        if uk == "standalone" {
            if members != 1 || first_mid != sg {
                return Err(CatalogueError::InvalidUnitInvariant(format!(
                    "{sg}: standalone must have 1 member matching source_group"
                )));
            }
        } else if members == 1 {
            if first_mid == sg {
                single_same += 1;
            } else {
                single_clause += 1;
            }
        }

        let cls = row.field("classification")?.as_str()?;
        let expected_sig = signal_for_class(cls).ok_or_else(|| {
            CatalogueError::SchemaViolation(format!("{sg}: unknown classification {cls}"))
        })?;
        let sigs = row.field("signals")?.as_arr()?;
        if sigs.len() != 1 {
            return Err(CatalogueError::SignalClassMismatch {
                group: sg,
                signal: format!("len={}", sigs.len()),
                classification: cls.to_string(),
            });
        }
        let sig = sigs[0].as_str()?;
        if sig != expected_sig {
            return Err(CatalogueError::SignalClassMismatch {
                group: sg,
                signal: sig.to_string(),
                classification: cls.to_string(),
            });
        }

        let stypes = row.field("source_types")?.as_arr()?;
        if stypes.is_empty() {
            return Err(CatalogueError::InvalidUnitInvariant(format!("{sg}: empty source_types")));
        }
        let mut prev_st: Option<String> = None;
        for st_val in stypes {
            let st = st_val.as_str()?;
            if !KNOWN_SOURCE_TYPES.contains(&st) {
                return Err(CatalogueError::SchemaViolation(format!("{sg}: unknown source_type {st}")));
            }
            if let Some(p) = &prev_st {
                if st <= p.as_str() {
                    return Err(CatalogueError::InvalidUnitInvariant(format!("{sg}: unsorted/dup source_type {st}")));
                }
            }
            prev_st = Some(st.to_string());
            all_source_types.insert(st.to_string());
        }

        let gl = row.field("graph_links")?.as_i128()?;
        if gl < 0 {
            return Err(CatalogueError::InvalidUnitInvariant(format!("{sg}: negative graph_links {gl}")));
        }
        if gl > 0 {
            nonzero_links += 1;
        }

        total_members += members;
        *counts_by_class.get_mut(cls).unwrap() += 1;
        *unit_counts.get_mut(uk).unwrap() += 1;
        if uk == "standalone" {
            *standalone_groups_by_class.get_mut(cls).unwrap() += 1;
        } else {
            *source_group_groups_by_class.get_mut(cls).unwrap() += 1;
            *source_group_members_by_class.get_mut(cls).unwrap() += members;
        }
    }

    for (cls, actual) in &counts_by_class {
        let hdr = counts_obj.field(cls)?.as_i128()?;
        if hdr != *actual as i128 {
            return Err(CatalogueError::HeaderCountMismatch(format!(
                "class {cls}: header={hdr} != actual={actual}"
            )));
        }
    }
    for (uk, actual) in &unit_counts {
        let hdr = unit_counts_obj.field(uk)?.as_i128()?;
        if hdr != *actual as i128 {
            return Err(CatalogueError::HeaderCountMismatch(format!(
                "unit_kind {uk}: header={hdr} != actual={actual}"
            )));
        }
    }

    Ok(CatalogueCensus {
        sha256: actual_sha,
        byte_length: raw_bytes.len(),
        schema_version,
        generated_from,
        total_groups: groups.len(),
        total_members,
        unique_member_ids: seen_member_ids.len(),
        counts_by_class,
        unit_counts,
        standalone_groups_by_class,
        source_group_groups_by_class,
        source_group_members_by_class,
        prefix_counts,
        single_member_source_groups_same_id: single_same,
        single_member_source_groups_clause_id: single_clause,
        nonzero_graph_links: nonzero_links,
        source_types: all_source_types.into_iter().collect(),
    })
}

pub fn check_naive_assumptions(census: &CatalogueCensus) -> Vec<NaiveAssumptionDefect> {
    let mut defects = Vec::new();
    if census.total_members != 27_109 {
        defects.push(NaiveAssumptionDefect {
            assumption_id: "NAIVE_LEDGER_ROW_COUNT_MATCH".into(),
            claim: "sum(members) == 27109 (AtlasSpineLinks SOURCE_CLAIM_OWED_REVIEW)".into(),
            actual: format!("sum(members) == {}, gap == {}", census.total_members, 27_109isize - census.total_members as isize),
        });
    }
    let total_single_sg =
        census.single_member_source_groups_same_id + census.single_member_source_groups_clause_id;
    if total_single_sg != 0 {
        defects.push(NaiveAssumptionDefect {
            assumption_id: "NAIVE_MEMBERS_ONE_IFF_STANDALONE".into(),
            claim: "members == 1 implies unit_kind == standalone".into(),
            actual: format!(
                "{} source_group rows have members == 1 ({} same_id + {} clause_id)",
                total_single_sg,
                census.single_member_source_groups_same_id,
                census.single_member_source_groups_clause_id
            ),
        });
    }
    if census.nonzero_graph_links == 0 {
        defects.push(NaiveAssumptionDefect {
            assumption_id: "NAIVE_GRAPH_LINKS_POPULATED".into(),
            claim: "catalogue encodes nontrivial graph_links (> 0 on linked units)".into(),
            actual: format!("0 / {} rows have graph_links > 0", census.total_groups),
        });
    }
    defects
}

pub fn id_in_cw_band(id: &str) -> bool {
    if let Some(rest) = id.strip_prefix("DER-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (10500..=10999).contains(&n);
        }
    }
    if let Some(rest) = id.strip_prefix("OWE-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (8000..=8999).contains(&n);
        }
    }
    false
}

pub fn audit_cw_dag_ids(dag_text: &str) -> Result<Vec<String>, CatalogueError> {
    let mut ids = Vec::new();
    let marker = "\"code\": \"CW-M";
    let mut search_from = 0usize;
    while let Some(rel) = dag_text[search_from..].find(marker) {
        let at = search_from + rel;
        let prior = &dag_text[..at];
        let id_key = prior
            .rfind("\"id\": \"")
            .ok_or_else(|| CatalogueError::SchemaViolation("missing id before CW-M code".into()))?;
        let id_start = id_key + "\"id\": \"".len();
        let id_end = dag_text[id_start..]
            .find('"')
            .ok_or_else(|| CatalogueError::SchemaViolation("unterminated id".into()))?
            + id_start;
        let id = &dag_text[id_start..id_end];
        if !id_in_cw_band(id) {
            return Err(CatalogueError::IdOutOfBand(id.to_string()));
        }
        ids.push(id.to_string());
        search_from = at + marker.len();
    }
    ids.sort();
    Ok(ids)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AxiomMask {
    pub propext: bool,
    pub quot_sound: bool,
    pub classical_choice: bool,
    pub sorry_ax: bool,
    pub other: BTreeSet<String>,
}

impl AxiomMask {
    pub fn empty() -> Self {
        Self {
            propext: false,
            quot_sound: false,
            classical_choice: false,
            sorry_ax: false,
            other: BTreeSet::new(),
        }
    }

    pub fn is_allowed(&self) -> bool {
        !self.classical_choice && !self.sorry_ax && self.other.is_empty()
    }

    pub fn join(&self, rhs: &Self) -> Self {
        let mut other = self.other.clone();
        other.extend(rhs.other.iter().cloned());
        Self {
            propext: self.propext || rhs.propext,
            quot_sound: self.quot_sound || rhs.quot_sound,
            classical_choice: self.classical_choice || rhs.classical_choice,
            sorry_ax: self.sorry_ax || rhs.sorry_ax,
            other,
        }
    }
}

pub fn transitive_closure_allowed(nodes: &[(&str, AxiomMask, &[usize])]) -> Vec<(String, bool)> {
    let n = nodes.len();
    let mut closures: Vec<AxiomMask> = nodes.iter().map(|(_, m, _)| m.clone()).collect();
    for _ in 0..n {
        for i in 0..n {
            for &dep in nodes[i].2 {
                closures[i] = closures[i].join(&closures[dep]);
            }
        }
    }
    nodes
        .iter()
        .enumerate()
        .map(|(i, (name, _, _))| ((*name).to_string(), closures[i].is_allowed()))
        .collect()
}

pub fn word_has(needle: &str, text: &str) -> bool {
    let bytes = text.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || bytes.len() < n.len() {
        return false;
    }
    let mut i = 0usize;
    while i + n.len() <= bytes.len() {
        if &bytes[i..i + n.len()] == n {
            let before_ok = i == 0 || (!bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_');
            let after = i + n.len();
            let after_ok =
                after == bytes.len() || (!bytes[after].is_ascii_alphanumeric() && bytes[after] != b'_');
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

pub fn parse_lean_axiom_output(stdout: &str) -> Result<usize, CatalogueError> {
    let mut count = 0usize;
    let mut in_bracket = false;
    let mut buf = String::new();
    let mut lines = Vec::new();
    for raw_line in stdout.lines() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if in_bracket {
            buf.push(' ');
            buf.push_str(trimmed);
            if trimmed.ends_with(']') {
                in_bracket = false;
                lines.push(buf.clone());
                buf.clear();
            }
        } else if trimmed.contains("depends on axioms:") {
            if trimmed.contains('[') && !trimmed.ends_with(']') {
                in_bracket = true;
                buf = trimmed.to_string();
            } else {
                lines.push(trimmed.to_string());
            }
        } else if trimmed.contains("does not depend on any axioms") {
            lines.push(trimmed.to_string());
        } else {
            return Err(CatalogueError::DisallowedLeanAxiom(format!(
                "unexpected Lean output line: {trimmed}"
            )));
        }
    }
    if in_bracket {
        return Err(CatalogueError::DisallowedLeanAxiom(format!("unclosed axiom list: {buf}")));
    }

    for line in lines {
        count += 1;
        if let Some(rest) = line.split("depends on axioms:").nth(1) {
            let inside = rest.trim().trim_start_matches('[').trim_end_matches(']');
            for ax in inside.split(',') {
                let ax = ax.trim();
                if ax.is_empty() {
                    continue;
                }
                if ax != "propext" && ax != "Quot.sound" {
                    return Err(CatalogueError::DisallowedLeanAxiom(format!("{ax} in {line}")));
                }
            }
        } else if !line.contains("does not depend on any axioms") {
            return Err(CatalogueError::DisallowedLeanAxiom(line));
        }
    }
    Ok(count)
}

pub fn run_lean_axiom_census(
    repo_root: &Path,
    lean_rel_path: &Path,
    expected_min_theorems: usize,
) -> Result<usize, CatalogueError> {
    let src = fs::read_to_string(repo_root.join(lean_rel_path))
        .map_err(|e| CatalogueError::Io(e.to_string()))?;
    for bad in ["sorry", "Classical.choice", "omega", "native_decide", "sorryAx"] {
        if word_has(bad, &src) {
            return Err(CatalogueError::ForbiddenLeanToken(bad.to_string()));
        }
    }
    let out = Command::new("lake")
        .args(["env", "lean", lean_rel_path.to_str().unwrap()])
        .current_dir(repo_root)
        .env_remove("OPENAI_API_KEY")
        .output()
        .map_err(|e| CatalogueError::Io(e.to_string()))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(CatalogueError::Io(format!("lake failed: {stdout}\n{stderr}")));
    }
    let count = parse_lean_axiom_output(&stdout)?;
    if count < expected_min_theorems {
        return Err(CatalogueError::SchemaViolation(format!(
            "expected >= {expected_min_theorems} theorem axiom reports, got {count}"
        )));
    }
    Ok(count)
}
