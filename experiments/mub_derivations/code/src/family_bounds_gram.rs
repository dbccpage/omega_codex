//! Monomial-indexed polynomial expansion, Hermitian interval positive-definiteness
//! certification (`certify_pd`), degree-6/8 Gram card verification (`verify_gram`),
//! squared-factor certificate replay (`factor_check`), and fast direct zero-float JSON
//! decoders for `.json.gz` Gram and factor cards.
//!
//! Zero floating-point operations anywhere in this module.
//!
//! AuthorityEffect: None.

#![allow(dead_code)]

use std::collections::HashMap;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::archive_io::{div_floor_bigint, gunzip_bytes, parse_decimal_rational, sha256_hex};
use crate::family_bounds::fixed_int::{
    format_scale_decimal, scale_bigint, ScaleR, ScaleZ, I256, U256,
};

/// Nibble-packed multiset of indices in `0..6` (degree <= 4).
/// Multiplying two monomials is integer addition `a + b`.
pub(crate) type MonoKey = u32;

pub(crate) const MONO_UNIT: [MonoKey; 6] = [
    1u32 << 0,
    1u32 << 4,
    1u32 << 8,
    1u32 << 12,
    1u32 << 16,
    1u32 << 20,
];

#[inline]
pub(crate) fn mono_from_indices(indices: &[usize]) -> Result<MonoKey, String> {
    let mut key = 0u32;
    for &idx in indices {
        if idx >= 6 {
            return Err(format!("monomial index {idx} out of range 0..6"));
        }
        if ((key >> (4 * idx)) & 0x0f) >= 15 {
            return Err(format!(
                "monomial index {idx} multiplicity exceeds 4-bit nibble capacity (15)"
            ));
        }
        key += MONO_UNIT[idx];
    }
    Ok(key)
}

#[inline]
pub(crate) fn mono_degree(m: MonoKey) -> usize {
    let mut sum = 0usize;
    for k in 0..6 {
        sum += ((m >> (4 * k)) & 0x0f) as usize;
    }
    sum
}

#[inline]
pub(crate) fn mono_index_sum(m: MonoKey) -> usize {
    let mut sum = 0usize;
    for k in 0..6 {
        sum += k * (((m >> (4 * k)) & 0x0f) as usize);
    }
    sum
}

#[inline]
pub(crate) fn mono_multinom(m: MonoKey) -> i128 {
    const FACT: [i128; 5] = [1, 1, 2, 6, 24];
    let mut deg = 0usize;
    let mut denom = 1i128;
    for k in 0..6 {
        let c = ((m >> (4 * k)) & 0x0f) as usize;
        deg += c;
        denom *= FACT[c];
    }
    FACT[deg] / denom
}

/// Generate all degree-`k` sorted tuples in `0..6` (matching `combinations_with_replacement(range(6), k)`).
pub(crate) fn mons_tuples(k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    fn rec(start: usize, rem: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        for i in start..6 {
            cur.push(i);
            rec(i, rem - 1, cur, out);
            cur.pop();
        }
    }
    rec(0, k, &mut cur, &mut out);
    out
}

pub(crate) fn mons_keys(k: usize) -> Vec<MonoKey> {
    mons_tuples(k)
        .into_iter()
        .map(|t| mono_from_indices(&t).expect("valid mono"))
        .collect()
}

/// Symmetric diagonal-pivoting Hermitian interval Schur-complement PD verifier.
/// Matches `verify_gram.py::certify_pd` bit-for-bit.
pub(crate) fn certify_pd(mat: &mut [Vec<ScaleZ>]) -> Result<ScaleR, String> {
    let n = mat.len();
    let mut smallest: Option<I256> = None;
    let mut ratio = vec![ScaleZ::ZERO; n];

    for i in 0..n {
        let mut p = i;
        let mut best_lo = mat[i][i].r.lo;
        for j in (i + 1)..n {
            let cand = mat[j][j].r.lo;
            if cand > best_lo {
                best_lo = cand;
                p = j;
            }
        }
        if p != i {
            mat.swap(i, p);
            for row in mat.iter_mut() {
                row.swap(i, p);
            }
        }
        let dg = mat[i][i].r;
        if !dg.lo.is_positive() {
            return Err(format!(
                "nonpositive pivot {i} of {n}: [{}, {}]",
                format_scale_decimal(dg.lo),
                format_scale_decimal(dg.hi)
            ));
        }
        smallest = Some(match smallest {
            None => dg.lo,
            Some(prev) => prev.min(dg.lo),
        });
        for j in (i + 1)..n {
            ratio[j] = mat[j][i].checked_div_real(dg)?;
        }
        for j in (i + 1)..n {
            let rj = ratio[j];
            for k in (i + 1)..=j {
                let v = mat[j][k] - rj * mat[k][i].conj();
                if k == j {
                    mat[j][j] = ScaleZ::from_re(v.r);
                } else {
                    mat[j][k] = v;
                    mat[k][j] = v.conj();
                }
            }
        }
    }
    let s = smallest.ok_or_else(|| "empty matrix in certify_pd".to_string())?;
    Ok(ScaleR::from_raw(s, s))
}

/// Build the degree-`(order, order)` target polynomial coefficients in clock coordinates:
/// `(1/3) * sum_r |<r, v>|^4 * ||v||^{2*(order-2)} - target * ||v||^{2*order}`.
/// Matches `verify_gram.py::coefficients` and `verify_node.py::substitute`.
pub(crate) fn target_coefficients_from_clock_rays(
    clock_rays: &[[ScaleZ; 6]; 18],
    order: usize,
    target: ScaleR,
) -> Result<HashMap<(MonoKey, MonoKey), ScaleZ>, String> {
    if !(2..=4).contains(&order) {
        return Err(format!(
            "invalid Gram order {order} (supported range 2..=4)"
        ));
    }
    let pairs_t = mons_tuples(2);
    let pairs_k: Vec<MonoKey> = pairs_t
        .iter()
        .map(|t| mono_from_indices(t).expect("pair mono"))
        .collect();
    let pairs_m: Vec<ScaleZ> = pairs_k
        .iter()
        .map(|&k| ScaleZ::from_int(mono_multinom(k), 0))
        .collect();

    let mut term: HashMap<(MonoKey, MonoKey), ScaleZ> = HashMap::with_capacity(512);
    let mut a_vals = [ScaleZ::ZERO; 21];
    for ray in clock_rays {
        for (idx, t) in pairs_t.iter().enumerate() {
            a_vals[idx] = pairs_m[idx] * ray[t[0]] * ray[t[1]];
        }
        for i in 0..21 {
            let ai_c = a_vals[i].conj();
            let pi = pairs_k[i];
            for j in 0..21 {
                let prod = ai_c * a_vals[j];
                let entry = term.entry((pi, pairs_k[j])).or_insert(ScaleZ::ZERO);
                *entry = *entry + prod;
            }
        }
    }

    let mut coeff: HashMap<(MonoKey, MonoKey), ScaleZ> = HashMap::with_capacity(2048);
    let three = ScaleR::from_int(3);
    for t in mons_keys(order - 2) {
        let fac = ScaleZ::from_re(ScaleR::from_int(mono_multinom(t)).checked_div(three)?);
        for (&(p, q), &z) in &term {
            let entry = coeff.entry((p + t, q + t)).or_insert(ScaleZ::ZERO);
            *entry = *entry + fac * z;
        }
    }
    for t in mons_keys(order) {
        let sub = ScaleZ::from_re(-(target * ScaleR::from_int(mono_multinom(t))));
        let entry = coeff.entry((t, t)).or_insert(ScaleZ::ZERO);
        *entry = *entry + sub;
    }
    Ok(coeff)
}

// ---------------------------------------------------------------------------
// Fast Direct Zero-Float Streaming JSON Parsers for Gram & Factor Cards
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(crate) struct ParsedGramBlock {
    pub monomials: Vec<(MonoKey, MonoKey)>,
    pub upper: Vec<(i128, i128)>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedGramCard {
    pub degree_per_side: usize,
    pub scale: i128,
    pub construction_bound: String,
    pub extra_polynomial: Option<String>,
    pub blocks: Vec<ParsedGramBlock>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedFactorBlock {
    pub monomials: Vec<(MonoKey, MonoKey)>,
    /// Lower-triangular rows flattened: row `i` sits at `i*(i+1)/2 .. (i+1)*(i+2)/2`.
    pub factor_flat: Vec<(i128, i128)>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedFactorCard {
    pub uv: [String; 2],
    pub claim: String,
    pub den: i128,
    pub blocks: Vec<ParsedFactorBlock>,
}

struct FastJsonReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> FastJsonReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    #[inline]
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        self.skip_ws();
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!(
                "JSON parse error: expected '{}' at offset {}",
                expected as char, self.pos
            ))
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.skip_ws();
        self.expect_byte(b'"')?;
        let start = self.pos;
        let mut has_escape = false;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                let slice = &self.bytes[start..self.pos];
                self.pos += 1;
                if !has_escape {
                    let s = std::str::from_utf8(slice)
                        .map_err(|e| format!("invalid UTF-8 in JSON string: {e}"))?;
                    return Ok(s.to_string());
                } else {
                    return unescape_json_string(slice);
                }
            }
            if b == b'\\' {
                has_escape = true;
                self.pos += 2;
            } else {
                self.pos += 1;
            }
        }
        Err("unterminated JSON string".to_string())
    }

    #[inline]
    fn parse_i128(&mut self) -> Result<i128, String> {
        self.skip_ws();
        let start = self.pos;
        let neg = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        if self.pos >= self.bytes.len() || !self.bytes[self.pos].is_ascii_digit() {
            return Err(format!("expected JSON integer at offset {start}"));
        }
        if self.bytes[self.pos] == b'0'
            && self.bytes.get(self.pos + 1).is_some_and(u8::is_ascii_digit)
        {
            return Err(format!(
                "invalid leading zero in JSON integer at offset {start}"
            ));
        }
        let mut acc = 0u128;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_digit() {
                acc = acc
                    .checked_mul(10)
                    .and_then(|v| v.checked_add((b - b'0') as u128))
                    .ok_or_else(|| format!("JSON integer overflow at offset {start}"))?;
                self.pos += 1;
            } else {
                break;
            }
        }
        if neg {
            if acc == (i128::MAX as u128) + 1 {
                Ok(i128::MIN)
            } else if acc <= i128::MAX as u128 {
                Ok(-(acc as i128))
            } else {
                Err(format!("negative JSON integer overflow at offset {start}"))
            }
        } else if acc <= i128::MAX as u128 {
            Ok(acc as i128)
        } else {
            Err(format!("positive JSON integer overflow at offset {start}"))
        }
    }

    fn parse_number_or_string(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.peek() == Some(b'"') {
            return self.parse_string();
        }
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_digit() || matches!(b, b'-' | b'+' | b'.' | b'e' | b'E') {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(format!("expected JSON number or string at offset {start}"));
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .map(|s| s.to_string())
            .map_err(|e| format!("invalid UTF-8 in JSON number: {e}"))
    }

    #[inline]
    fn parse_i128_pair(&mut self) -> Result<(i128, i128), String> {
        self.expect_byte(b'[')?;
        let re = self.parse_i128()?;
        self.expect_byte(b',')?;
        let im = self.parse_i128()?;
        self.expect_byte(b']')?;
        Ok((re, im))
    }

    fn parse_mono_indices(&mut self) -> Result<(MonoKey, usize), String> {
        self.expect_byte(b'[')?;
        self.skip_ws();
        let mut key = 0u32;
        let mut len = 0usize;
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok((key, len));
        }
        loop {
            let idx = self.parse_i128()?;
            if !(0..6).contains(&idx) {
                return Err(format!("monomial index {idx} out of 0..6"));
            }
            let idx_usize = idx as usize;
            if ((key >> (4 * idx_usize)) & 0x0f) >= 15 {
                return Err(format!(
                    "monomial index {idx_usize} multiplicity exceeds 4-bit nibble capacity (15)"
                ));
            }
            key += MONO_UNIT[idx_usize];
            len += 1;
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok((key, len));
                }
                _ => {
                    return Err(format!(
                        "expected ',' or ']' in monomial at offset {}",
                        self.pos
                    ))
                }
            }
        }
    }

    fn parse_monomial_list(
        &mut self,
        expected_order: Option<usize>,
    ) -> Result<Vec<(MonoKey, MonoKey)>, String> {
        self.expect_byte(b'[')?;
        self.skip_ws();
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(out);
        }
        loop {
            self.expect_byte(b'[')?;
            let (a, la) = self.parse_mono_indices()?;
            self.expect_byte(b',')?;
            let (b, lb) = self.parse_mono_indices()?;
            self.expect_byte(b']')?;
            if let Some(ord) = expected_order {
                if la + lb != ord {
                    return Err(format!("monomial degree {} != expected {ord}", la + lb));
                }
            }
            out.push((a, b));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(out);
                }
                _ => {
                    return Err(format!(
                        "expected ',' or ']' in monomials at offset {}",
                        self.pos
                    ))
                }
            }
        }
    }

    fn skip_value(&mut self, depth: usize) -> Result<(), String> {
        const MAX_JSON_DEPTH: usize = 256;
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded maximum".to_string());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'"') => {
                let _ = self.parse_string()?;
                Ok(())
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    let _ = self.parse_string()?;
                    self.expect_byte(b':')?;
                    self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(format!("malformed skipped object at {}", self.pos)),
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(format!("malformed skipped array at {}", self.pos)),
                    }
                }
            }
            Some(b't') => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                    self.pos += 4;
                    Ok(())
                } else {
                    Err(format!("invalid literal at {}", self.pos))
                }
            }
            Some(b'f') => {
                if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                    self.pos += 5;
                    Ok(())
                } else {
                    Err(format!("invalid literal at {}", self.pos))
                }
            }
            Some(b'n') => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"null") {
                    self.pos += 4;
                    Ok(())
                } else {
                    Err(format!("invalid literal at {}", self.pos))
                }
            }
            Some(b'-') | Some(b'0'..=b'9') => {
                let _ = self.parse_number_or_string()?;
                Ok(())
            }
            _ => Err(format!(
                "unexpected token while skipping JSON at {}",
                self.pos
            )),
        }
    }
}

fn unescape_json_string(slice: &[u8]) -> Result<String, String> {
    let text =
        std::str::from_utf8(slice).map_err(|e| format!("invalid UTF-8 in JSON string: {e}"))?;
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            let esc = chars
                .next()
                .ok_or_else(|| "unterminated escape".to_string())?;
            match esc {
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                '/' => out.push('/'),
                'b' => out.push('\u{0008}'),
                'f' => out.push('\u{000c}'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                other => return Err(format!("unsupported JSON escape \\{other}")),
            }
        } else {
            if (ch as u32) < 0x20 {
                return Err(format!(
                    "unescaped control character U+{:04X} in JSON string",
                    ch as u32
                ));
            }
            out.push(ch);
        }
    }
    Ok(out)
}

/// Fast zero-float direct parser for `gram.json.gz` (already gunzipped bytes).
pub(crate) fn parse_gram_json_direct(bytes: &[u8]) -> Result<ParsedGramCard, String> {
    let mut r = FastJsonReader::new(bytes);
    r.expect_byte(b'{')?;
    let mut degree_per_side: Option<usize> = None;
    let mut scale: Option<i128> = None;
    let mut construction_bound: Option<String> = None;
    let mut extra_polynomial: Option<String> = None;
    let mut blocks: Option<Vec<ParsedGramBlock>> = None;

    r.skip_ws();
    if r.peek() != Some(b'}') {
        loop {
            let key = r.parse_string()?;
            r.expect_byte(b':')?;
            match key.as_str() {
                "degree_per_side" => {
                    let v = r.parse_i128()?;
                    degree_per_side =
                        Some(usize::try_from(v).map_err(|_| "negative degree_per_side")?);
                }
                "scale" => {
                    scale = Some(r.parse_i128()?);
                }
                "construction_bound" => {
                    construction_bound = Some(r.parse_number_or_string()?);
                }
                "extra_polynomial" => {
                    r.skip_ws();
                    if r.peek() == Some(b'n') {
                        r.skip_value(0)?;
                    } else if r.peek() == Some(b'"') {
                        let s = r.parse_string()?;
                        if !s.is_empty() {
                            extra_polynomial = Some(s);
                        }
                    } else {
                        r.skip_value(0)?;
                    }
                }
                "blocks" => {
                    r.expect_byte(b'[')?;
                    let mut parsed_blocks = Vec::new();
                    r.skip_ws();
                    if r.peek() != Some(b']') {
                        loop {
                            r.expect_byte(b'{')?;
                            let mut monomials = None;
                            let mut upper = None;
                            r.skip_ws();
                            if r.peek() != Some(b'}') {
                                loop {
                                    let bk = r.parse_string()?;
                                    r.expect_byte(b':')?;
                                    match bk.as_str() {
                                        "monomials" => {
                                            monomials = Some(r.parse_monomial_list(None)?);
                                        }
                                        "upper" => {
                                            r.expect_byte(b'[')?;
                                            let mut items = Vec::new();
                                            r.skip_ws();
                                            if r.peek() != Some(b']') {
                                                loop {
                                                    items.push(r.parse_i128_pair()?);
                                                    r.skip_ws();
                                                    match r.peek() {
                                                        Some(b',') => r.pos += 1,
                                                        Some(b']') => {
                                                            r.pos += 1;
                                                            break;
                                                        }
                                                        _ => {
                                                            return Err(
                                                                "malformed gram upper array"
                                                                    .to_string(),
                                                            )
                                                        }
                                                    }
                                                }
                                            } else {
                                                r.pos += 1;
                                            }
                                            upper = Some(items);
                                        }
                                        _ => r.skip_value(0)?,
                                    }
                                    r.skip_ws();
                                    match r.peek() {
                                        Some(b',') => r.pos += 1,
                                        Some(b'}') => {
                                            r.pos += 1;
                                            break;
                                        }
                                        _ => return Err("malformed gram block object".to_string()),
                                    }
                                }
                            } else {
                                r.pos += 1;
                            }
                            parsed_blocks.push(ParsedGramBlock {
                                monomials: monomials.ok_or("gram block missing monomials")?,
                                upper: upper.ok_or("gram block missing upper")?,
                            });
                            r.skip_ws();
                            match r.peek() {
                                Some(b',') => r.pos += 1,
                                Some(b']') => {
                                    r.pos += 1;
                                    break;
                                }
                                _ => return Err("malformed gram blocks array".to_string()),
                            }
                        }
                    } else {
                        r.pos += 1;
                    }
                    blocks = Some(parsed_blocks);
                }
                _ => r.skip_value(0)?,
            }
            r.skip_ws();
            match r.peek() {
                Some(b',') => r.pos += 1,
                Some(b'}') => {
                    r.pos += 1;
                    break;
                }
                _ => return Err("malformed gram card JSON object".to_string()),
            }
        }
    } else {
        r.pos += 1;
    }
    r.skip_ws();
    if r.pos != r.bytes.len() {
        return Err(format!(
            "trailing bytes in gram card JSON at offset {}",
            r.pos
        ));
    }

    Ok(ParsedGramCard {
        degree_per_side: degree_per_side.ok_or("gram card missing degree_per_side")?,
        scale: scale.ok_or("gram card missing scale")?,
        construction_bound: construction_bound.ok_or("gram card missing construction_bound")?,
        extra_polynomial,
        blocks: blocks.ok_or("gram card missing blocks")?,
    })
}

/// Fast zero-float direct parser for `factor.json.gz` (already gunzipped bytes).
pub(crate) fn parse_factor_json_direct(bytes: &[u8]) -> Result<ParsedFactorCard, String> {
    let mut r = FastJsonReader::new(bytes);
    r.expect_byte(b'{')?;
    let mut uv: Option<[String; 2]> = None;
    let mut claim: Option<String> = None;
    let mut den: Option<i128> = None;
    let mut blocks: Option<Vec<ParsedFactorBlock>> = None;

    r.skip_ws();
    if r.peek() != Some(b'}') {
        loop {
            let key = r.parse_string()?;
            r.expect_byte(b':')?;
            match key.as_str() {
                "uv" => {
                    r.expect_byte(b'[')?;
                    let u = r.parse_number_or_string()?;
                    r.expect_byte(b',')?;
                    let v = r.parse_number_or_string()?;
                    r.expect_byte(b']')?;
                    uv = Some([u, v]);
                }
                "claim" => {
                    claim = Some(r.parse_number_or_string()?);
                }
                "den" => {
                    den = Some(r.parse_i128()?);
                }
                "blocks" => {
                    r.expect_byte(b'[')?;
                    let mut parsed_blocks = Vec::with_capacity(6);
                    r.skip_ws();
                    if r.peek() != Some(b']') {
                        loop {
                            r.expect_byte(b'{')?;
                            let mut monomials = None;
                            let mut factor_flat = None;
                            r.skip_ws();
                            if r.peek() != Some(b'}') {
                                loop {
                                    let bk = r.parse_string()?;
                                    r.expect_byte(b':')?;
                                    match bk.as_str() {
                                        "monomials" => {
                                            monomials = Some(r.parse_monomial_list(Some(3))?);
                                        }
                                        "factor" => {
                                            r.expect_byte(b'[')?;
                                            let mut flat = Vec::with_capacity(903);
                                            let mut row_idx = 0usize;
                                            r.skip_ws();
                                            if r.peek() != Some(b']') {
                                                loop {
                                                    r.expect_byte(b'[')?;
                                                    let mut col_count = 0usize;
                                                    r.skip_ws();
                                                    if r.peek() != Some(b']') {
                                                        loop {
                                                            flat.push(r.parse_i128_pair()?);
                                                            col_count += 1;
                                                            r.skip_ws();
                                                            match r.peek() {
                                                                Some(b',') => r.pos += 1,
                                                                Some(b']') => {
                                                                    r.pos += 1;
                                                                    break;
                                                                }
                                                                _ => {
                                                                    return Err(
                                                                        "malformed factor row"
                                                                            .to_string(),
                                                                    )
                                                                }
                                                            }
                                                        }
                                                    } else {
                                                        r.pos += 1;
                                                    }
                                                    if col_count != row_idx + 1 {
                                                        return Err(format!(
                                                            "factor row {row_idx} has {col_count} entries, expected {}",
                                                            row_idx + 1
                                                        ));
                                                    }
                                                    row_idx += 1;
                                                    r.skip_ws();
                                                    match r.peek() {
                                                        Some(b',') => r.pos += 1,
                                                        Some(b']') => {
                                                            r.pos += 1;
                                                            break;
                                                        }
                                                        _ => {
                                                            return Err(
                                                                "malformed factor rows".to_string()
                                                            )
                                                        }
                                                    }
                                                }
                                            } else {
                                                r.pos += 1;
                                            }
                                            factor_flat = Some(flat);
                                        }
                                        _ => r.skip_value(0)?,
                                    }
                                    r.skip_ws();
                                    match r.peek() {
                                        Some(b',') => r.pos += 1,
                                        Some(b'}') => {
                                            r.pos += 1;
                                            break;
                                        }
                                        _ => return Err("malformed factor block".to_string()),
                                    }
                                }
                            } else {
                                r.pos += 1;
                            }
                            let mons = monomials.ok_or("factor block missing monomials")?;
                            let flat = factor_flat.ok_or("factor block missing factor")?;
                            let n = mons.len();
                            if flat.len() != n * (n + 1) / 2 {
                                return Err(format!(
                                    "factor block flat size {} != n*(n+1)/2 for n={n}",
                                    flat.len()
                                ));
                            }
                            parsed_blocks.push(ParsedFactorBlock {
                                monomials: mons,
                                factor_flat: flat,
                            });
                            r.skip_ws();
                            match r.peek() {
                                Some(b',') => r.pos += 1,
                                Some(b']') => {
                                    r.pos += 1;
                                    break;
                                }
                                _ => return Err("malformed factor blocks array".to_string()),
                            }
                        }
                    } else {
                        r.pos += 1;
                    }
                    blocks = Some(parsed_blocks);
                }
                _ => r.skip_value(0)?,
            }
            r.skip_ws();
            match r.peek() {
                Some(b',') => r.pos += 1,
                Some(b'}') => {
                    r.pos += 1;
                    break;
                }
                _ => return Err("malformed factor card JSON object".to_string()),
            }
        }
    } else {
        r.pos += 1;
    }
    r.skip_ws();
    if r.pos != r.bytes.len() {
        return Err(format!(
            "trailing bytes in factor card JSON at offset {}",
            r.pos
        ));
    }

    Ok(ParsedFactorCard {
        uv: uv.ok_or("factor card missing uv")?,
        claim: claim.ok_or("factor card missing claim")?,
        den: den.ok_or("factor card missing den")?,
        blocks: blocks.ok_or("factor card missing blocks")?,
    })
}

// ---------------------------------------------------------------------------
// Gram Card Verification (`verify_gram.py::run`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(crate) struct GramVerificationResult {
    pub pure_state_lower_bound: ScaleR,
    pub pure_state_lower_decimal: String,
    pub unrepresented_error_decimal: String,
    pub degree_per_side: usize,
    pub block_dimensions: Vec<usize>,
    pub smallest_pivots: Vec<ScaleR>,
    pub card_sha256: String,
}

/// Replay a degree-6 or degree-8 Gram card from raw `.json.gz` bytes.
/// Matches `verify_gram.py::run` bit-for-bit.
/// `diagonal_subtract_block0`: if non-zero, subtracts this scaled integer from `(0, 0)` of block 0
/// (used by negative mutation controls to break PD).
pub(crate) fn verify_gram_gz_bytes<F>(
    raw_gz: &[u8],
    clock_rays: &[[ScaleZ; 6]; 18],
    extra: Option<F>,
    diagonal_subtract_block0: i128,
) -> Result<GramVerificationResult, String>
where
    F: FnOnce(&mut HashMap<(MonoKey, MonoKey), ScaleZ>) -> Result<(), String>,
{
    let card_sha256 = sha256_hex(raw_gz);
    let decompressed = gunzip_bytes(raw_gz)?;
    let mut card = parse_gram_json_direct(&decompressed)?;
    if diagonal_subtract_block0 != 0 {
        if let Some(b0) = card.blocks.first_mut() {
            if let Some(d0) = b0.upper.first_mut() {
                d0.0 -= diagonal_subtract_block0;
            }
        }
    }
    let order = card.degree_per_side;
    let scale = card.scale;
    if scale <= 0 {
        return Err("gram card has nonpositive scale".to_string());
    }
    let target = ScaleR::from_decimal_str(&card.construction_bound)?;
    let mut coeff = target_coefficients_from_clock_rays(clock_rays, order, target)?;

    if let Some(extra_fn) = extra {
        extra_fn(&mut coeff)?;
    } else if card.extra_polynomial.is_some() {
        return Err("gram card declares extra_polynomial without an exterior modifier".to_string());
    }

    let mut blocks: Vec<Vec<Vec<ScaleZ>>> = Vec::with_capacity(card.blocks.len());
    let mut groups: HashMap<(MonoKey, MonoKey), Vec<(usize, usize, usize)>> =
        HashMap::with_capacity(2048);
    let mut sums: HashMap<(MonoKey, MonoKey), ScaleZ> = HashMap::with_capacity(2048);

    for (bi, block) in card.blocks.iter().enumerate() {
        let n = block.monomials.len();
        if block.upper.len() != n * (n + 1) / 2 {
            return Err(format!(
                "gram block {bi} upper length {} != {}",
                block.upper.len(),
                n * (n + 1) / 2
            ));
        }
        for &(a, b) in &block.monomials {
            if mono_degree(a) + mono_degree(b) != order {
                return Err(format!("gram block {bi} monomial degree mismatch"));
            }
        }
        let mut mat = vec![vec![ScaleZ::ZERO; n]; n];
        let mut idx = 0usize;
        for j in 0..n {
            for t in j..n {
                let (re_i, im_i) = block.upper[idx];
                idx += 1;
                if j == t && im_i != 0 {
                    return Err(format!(
                        "gram block {bi} diagonal ({j},{j}) has nonzero imag {im_i}"
                    ));
                }
                let v = ScaleZ::new(
                    ScaleR::from_ratio_i128(re_i, scale)?,
                    ScaleR::from_ratio_i128(im_i, scale)?,
                );
                mat[j][t] = v;
                mat[t][j] = v.conj();
            }
        }
        for (j, &(a, b)) in block.monomials.iter().enumerate() {
            for (t, &(c, d)) in block.monomials.iter().enumerate() {
                let m = (b + c, a + d);
                groups.entry(m).or_default().push((bi, j, t));
                let entry = sums.entry(m).or_insert(ScaleZ::ZERO);
                *entry = *entry + mat[j][t];
            }
        }
        blocks.push(mat);
    }

    for (m, items) in &groups {
        let desired = coeff.remove(m).unwrap_or(ScaleZ::ZERO);
        let cur = sums.get(m).copied().unwrap_or(ScaleZ::ZERO);
        let delta = (desired - cur).checked_div_real(ScaleR::from_int(items.len() as i128))?;
        for &(bi, j, t) in items {
            blocks[bi][j][t] = blocks[bi][j][t] + delta;
        }
    }

    let mut missing = U256::ZERO;
    for v in coeff.values() {
        missing = missing.add_unchecked(v.l1_upper_u256());
    }
    let missing_i256 = I256::from_u256(missing);
    let missing_r = ScaleR::from_raw(missing_i256, missing_i256);

    let block_dimensions: Vec<usize> = blocks.iter().map(|b| b.len()).collect();
    let mut smallest_pivots = Vec::with_capacity(blocks.len());
    for mat in &mut blocks {
        smallest_pivots.push(certify_pd(mat)?);
    }
    let lower = target - missing_r;
    let lower_dec = lower.bounds_decimal().0;
    let err_dec = missing_r.bounds_decimal().1;

    Ok(GramVerificationResult {
        pure_state_lower_bound: lower,
        pure_state_lower_decimal: lower_dec,
        unrepresented_error_decimal: err_dec,
        degree_per_side: order,
        block_dimensions,
        smallest_pivots,
        card_sha256,
    })
}

// ---------------------------------------------------------------------------
// Squared-Factor Replay (`chart/factor_check.py::replay`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(crate) struct FactorReplayResult {
    pub uv: [BigRational; 2],
    pub lower: BigRational,
    pub alpha: ScaleZ,
    pub card_sha256: String,
    pub coeff_error_upper: BigRational,
}

/// Replay a squared-factor certificate `factor.json.gz` using checked `i128` for `L L*`
/// (with automatic `BigInt` fallback on overflow). Matches `factor_check.py::replay` bit-for-bit.
pub(crate) fn replay_factor_gz_bytes<F>(
    raw_gz: &[u8],
    clock_provider: F,
    perturb_factor_entry: Option<(usize, usize, i128)>,
) -> Result<FactorReplayResult, String>
where
    F: FnOnce(&BigRational, &BigRational) -> Result<([[ScaleZ; 6]; 18], ScaleZ), String>,
{
    let card_sha256 = sha256_hex(raw_gz);
    let decompressed = gunzip_bytes(raw_gz)?;
    let mut data = parse_factor_json_direct(&decompressed)?;
    if let Some((bi, flat_idx, delta)) = perturb_factor_entry {
        if let Some(block) = data.blocks.get_mut(bi) {
            if let Some(slot) = block.factor_flat.get_mut(flat_idx) {
                slot.0 += delta;
            }
        }
    }

    let u = parse_decimal_rational(&data.uv[0])?;
    let v = parse_decimal_rational(&data.uv[1])?;
    let g_den = data.den;
    if g_den <= 0 {
        return Err("factor card has nonpositive den".to_string());
    }
    let (exact, alpha) = clock_provider(&u, &v)?;

    let v_scale = BigInt::from(10u32).pow(22);
    let s_big = scale_bigint();
    let two_s = &s_big << 1usize;

    let mut rays = [[(0i128, 0i128); 6]; 18];
    let mut err_max = BigInt::zero();
    for (r_idx, row) in exact.iter().enumerate() {
        for (c_idx, z) in row.iter().enumerate() {
            let mut pair = [0i128; 2];
            for (slot, a) in [z.r, z.i].iter().enumerate() {
                let lo_b = a.lo.to_bigint();
                let hi_b = a.hi.to_bigint();
                let num = (&lo_b + &hi_b) * &v_scale;
                let k_b = div_floor_bigint(&num, &two_s);
                let e1 = (&lo_b * &v_scale - &k_b * &s_big).abs();
                let e2 = (&hi_b * &v_scale - &k_b * &s_big).abs();
                if e1 > err_max {
                    err_max = e1;
                }
                if e2 > err_max {
                    err_max = e2;
                }
                pair[slot] = k_b
                    .to_i128()
                    .ok_or_else(|| "factor_check ray coordinate exceeds i128".to_string())?;
            }
            rays[r_idx][c_idx] = (pair[0], pair[1]);
        }
    }

    let eps = BigRational::new(err_max, &s_big * &v_scale);
    let four_eps = BigRational::from_integer(BigInt::from(4u32)) * &eps;
    let one_plus = BigRational::one() + &four_eps;
    let basis_err = BigRational::from_integer(BigInt::from(24u32))
        * &four_eps
        * &one_plus
        * &one_plus
        * &one_plus;

    // Expand degree-(3, 3) target polynomial over V^4 using exact stack I256/I384
    // arithmetic in a flat 21x21 table (zero heap allocations inside the 18x21x21 loop;
    // max magnitude <= 36 * 16 * 10^88 < 2^302 << 2^384).
    #[derive(Clone, Copy, Default)]
    struct I384 {
        neg: bool,
        mag: [u64; 6],
    }
    impl I384 {
        const ZERO: Self = Self {
            neg: false,
            mag: [0; 6],
        };
        #[inline]
        fn from_signed_u512(neg: bool, limbs: [u64; 8]) -> Self {
            assert!(limbs[6] == 0 && limbs[7] == 0, "I384 product overflow");
            let mag = [limbs[0], limbs[1], limbs[2], limbs[3], limbs[4], limbs[5]];
            let is_z = (mag[0] | mag[1] | mag[2] | mag[3] | mag[4] | mag[5]) == 0;
            Self {
                neg: !is_z && neg,
                mag,
            }
        }
        #[inline]
        fn neg_val(self) -> Self {
            let is_z =
                (self.mag[0] | self.mag[1] | self.mag[2] | self.mag[3] | self.mag[4] | self.mag[5])
                    == 0;
            Self {
                neg: !is_z && !self.neg,
                mag: self.mag,
            }
        }
        #[inline]
        fn add_val(self, rhs: Self) -> Self {
            if self.neg == rhs.neg {
                let mut out = [0u64; 6];
                let mut carry = 0u128;
                for i in 0..6 {
                    let s = self.mag[i] as u128 + rhs.mag[i] as u128 + carry;
                    out[i] = s as u64;
                    carry = s >> 64;
                }
                assert!(carry == 0, "I384 add overflow");
                let is_z = (out[0] | out[1] | out[2] | out[3] | out[4] | out[5]) == 0;
                Self {
                    neg: !is_z && self.neg,
                    mag: out,
                }
            } else {
                let mut ord = std::cmp::Ordering::Equal;
                for i in (0..6).rev() {
                    if self.mag[i] != rhs.mag[i] {
                        ord = self.mag[i].cmp(&rhs.mag[i]);
                        break;
                    }
                }
                let (neg, hi, lo) = match ord {
                    std::cmp::Ordering::Equal => return Self::ZERO,
                    std::cmp::Ordering::Greater => (self.neg, self.mag, rhs.mag),
                    std::cmp::Ordering::Less => (rhs.neg, rhs.mag, self.mag),
                };
                let mut out = [0u64; 6];
                let mut borrow = 0u128;
                for i in 0..6 {
                    let a = hi[i] as u128;
                    let b = lo[i] as u128 + borrow;
                    if a >= b {
                        out[i] = (a - b) as u64;
                        borrow = 0;
                    } else {
                        out[i] = ((1u128 << 64) + a - b) as u64;
                        borrow = 1;
                    }
                }
                Self { neg, mag: out }
            }
        }
        fn to_bigint(self) -> BigInt {
            let mut bytes = [0u8; 48];
            for i in 0..6 {
                bytes[i * 8..(i + 1) * 8].copy_from_slice(&self.mag[i].to_le_bytes());
            }
            let mag = BigInt::from_bytes_le(num_bigint::Sign::Plus, &bytes);
            if self.neg {
                -mag
            } else {
                mag
            }
        }
    }

    #[inline]
    fn mul_i128_to_i256(x: i128, y: i128) -> I256 {
        if x == 0 || y == 0 {
            return I256::ZERO;
        }
        let neg = (x < 0) ^ (y < 0);
        let p = U256::from_u128(x.unsigned_abs()).mul_full(U256::from_u128(y.unsigned_abs()));
        debug_assert!(p[4] == 0 && p[5] == 0 && p[6] == 0 && p[7] == 0);
        I256::from_parts(neg, U256([p[0], p[1], p[2], p[3]]))
    }

    #[inline]
    fn mul_i256_to_i384(a: I256, b: I256) -> I384 {
        if a.is_zero() || b.is_zero() {
            return I384::ZERO;
        }
        I384::from_signed_u512(a.neg ^ b.neg, a.mag.mul_full(b.mag))
    }

    let pairs_t = mons_tuples(2);
    let pairs_k: Vec<MonoKey> = pairs_t
        .iter()
        .map(|t| mono_from_indices(t).expect("pair"))
        .collect();

    let mut obs_flat = vec![(I384::ZERO, I384::ZERO); 441];
    let mut vals = [(I256::ZERO, I256::ZERO, false); 21];

    for ray in &rays {
        for (idx, t) in pairs_t.iter().enumerate() {
            let p = t[0];
            let q = t[1];
            let (a, b) = ray[p];
            let (c, d) = ray[q];
            if (a == 0 && b == 0) || (c == 0 && d == 0) {
                vals[idx] = (I256::ZERO, I256::ZERO, false);
                continue;
            }
            let mut re = mul_i128_to_i256(a, c).sub_val(mul_i128_to_i256(b, d));
            let mut im = mul_i128_to_i256(a, d).add_val(mul_i128_to_i256(b, c));
            if p != q {
                re = re.add_val(re);
                im = im.add_val(im);
            }
            let nz = !re.is_zero() || !im.is_zero();
            vals[idx] = (re, im, nz);
        }
        for i in 0..21 {
            if !vals[i].2 {
                continue;
            }
            let (a0, a1, _) = vals[i];
            // Diagonal j == i
            {
                let re = mul_i256_to_i384(a0, a0).add_val(mul_i256_to_i384(a1, a1));
                let slot = &mut obs_flat[i * 21 + i];
                slot.0 = slot.0.add_val(re);
            }
            // Off-diagonal j > i (Hermitian)
            for j in (i + 1)..21 {
                if !vals[j].2 {
                    continue;
                }
                let (b0, b1, _) = vals[j];
                let re = mul_i256_to_i384(a0, b0).add_val(mul_i256_to_i384(a1, b1));
                let im = mul_i256_to_i384(a0, b1).add_val(mul_i256_to_i384(a1, b0).neg_val());
                let s1 = &mut obs_flat[i * 21 + j];
                s1.0 = s1.0.add_val(re);
                s1.1 = s1.1.add_val(im);
                let s2 = &mut obs_flat[j * 21 + i];
                s2.0 = s2.0.add_val(re);
                s2.1 = s2.1.add_val(im.neg_val());
            }
        }
    }

    let mut out_poly: HashMap<(MonoKey, MonoKey), (BigInt, BigInt)> = HashMap::with_capacity(2048);
    for i in 0..21 {
        let pi = pairs_k[i];
        for j in 0..21 {
            let (re_s, im_s) = obs_flat[i * 21 + j];
            if re_s.mag.iter().all(|&l| l == 0) && im_s.mag.iter().all(|&l| l == 0) {
                continue;
            }
            let pj = pairs_k[j];
            let a = re_s.to_bigint();
            let b = im_s.to_bigint();
            for &u_k in &MONO_UNIT {
                let entry = out_poly
                    .entry((pi + u_k, pj + u_k))
                    .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                entry.0 += &a;
                entry.1 += &b;
            }
        }
    }

    // Expand L L* using checked i128 inner loop with automatic BigInt fallback on overflow!
    let mut gram_i128: HashMap<(MonoKey, MonoKey), (i128, i128)> = HashMap::with_capacity(2048);
    let mut gram_big: Option<HashMap<(MonoKey, MonoKey), (BigInt, BigInt)>> = None;

    for block in &data.blocks {
        let n = block.monomials.len();
        let flat = &block.factor_flat;
        for i in 0..n {
            let (a, b) = block.monomials[i];
            let row_i_off = i * (i + 1) / 2;
            for j in 0..=i {
                let (c, d) = block.monomials[j];
                let row_j_off = j * (j + 1) / 2;
                let row_i = &flat[row_i_off..row_i_off + j + 1];
                let row_j = &flat[row_j_off..row_j_off + j + 1];

                // Try checked i128 dot product first.
                let mut re_i: i128 = 0;
                let mut im_i: i128 = 0;
                let mut overflowed = false;
                for (&(x, y), &(z, w)) in row_i.iter().zip(row_j.iter()) {
                    let prod_opt = (|| -> Option<(i128, i128)> {
                        let p_re = x.checked_mul(z)?.checked_add(y.checked_mul(w)?)?;
                        let p_im = y.checked_mul(z)?.checked_sub(x.checked_mul(w)?)?;
                        Some((re_i.checked_add(p_re)?, im_i.checked_add(p_im)?))
                    })();
                    match prod_opt {
                        Some((nr, ni)) => {
                            re_i = nr;
                            im_i = ni;
                        }
                        None => {
                            overflowed = true;
                            break;
                        }
                    }
                }

                let key1 = (b + c, a + d);
                let key2 = (a + d, b + c);

                if !overflowed && gram_big.is_none() {
                    let ok1 = {
                        let e = gram_i128.entry(key1).or_insert((0, 0));
                        match (e.0.checked_add(re_i), e.1.checked_add(im_i)) {
                            (Some(nr), Some(ni)) => {
                                *e = (nr, ni);
                                true
                            }
                            _ => false,
                        }
                    };
                    if ok1 {
                        if i != j {
                            let ok2 = {
                                let e = gram_i128.entry(key2).or_insert((0, 0));
                                match (e.0.checked_add(re_i), e.1.checked_sub(im_i)) {
                                    (Some(nr), Some(ni)) => {
                                        *e = (nr, ni);
                                        true
                                    }
                                    _ => false,
                                }
                            };
                            if ok2 {
                                continue;
                            }
                            // Undo key1 addition before migrating to BigInt.
                            let e1 = gram_i128.get_mut(&key1).expect("key1 present");
                            e1.0 -= re_i;
                            e1.1 -= im_i;
                        } else {
                            continue;
                        }
                    }
                }

                // Fallback to exact BigInt accumulator.
                let map = gram_big.get_or_insert_with(|| {
                    gram_i128
                        .drain()
                        .map(|(k, (r, im))| (k, (BigInt::from(r), BigInt::from(im))))
                        .collect()
                });
                let mut re_b = BigInt::zero();
                let mut im_b = BigInt::zero();
                for (&(x, y), &(z, w)) in row_i.iter().zip(row_j.iter()) {
                    let xb = BigInt::from(x);
                    let yb = BigInt::from(y);
                    let zb = BigInt::from(z);
                    let wb = BigInt::from(w);
                    re_b += &xb * &zb + &yb * &wb;
                    im_b += &yb * &zb - &xb * &wb;
                }
                {
                    let e = map
                        .entry(key1)
                        .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                    e.0 += &re_b;
                    e.1 += &im_b;
                }
                if i != j {
                    let e = map
                        .entry(key2)
                        .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                    e.0 += re_b;
                    e.1 -= im_b;
                }
            }
        }
    }

    // Combine out_poly and gram against bound on common integer denominator.
    let bound = parse_decimal_rational(&data.claim)?;
    let v4 = v_scale.pow(4);
    let g2 = BigInt::from(g_den) * BigInt::from(g_den);
    let three_v4 = BigInt::from(3u32) * &v4;
    let common_den = &three_v4 * &g2 * bound.denom();
    let c1 = &g2 * bound.denom();
    let c2 = &three_v4 * bound.denom();
    let c3 = &three_v4 * &g2 * bound.numer();

    let mut total_abs = BigInt::zero();
    if let Some(mut g_map) = gram_big {
        for (m, (a, b)) in out_poly {
            let (c, d) = g_map
                .remove(&m)
                .unwrap_or_else(|| (BigInt::zero(), BigInt::zero()));
            let mut re = &a * &c1 - &c * &c2;
            if m.0 == m.1 {
                re -= BigInt::from(mono_multinom(m.0)) * &c3;
            }
            let im = &b * &c1 - &d * &c2;
            total_abs += re.abs() + im.abs();
        }
        for (m, (c, d)) in g_map {
            let mut re = -(&c * &c2);
            if m.0 == m.1 {
                re -= BigInt::from(mono_multinom(m.0)) * &c3;
            }
            let im = -(&d * &c2);
            total_abs += re.abs() + im.abs();
        }
    } else {
        for (m, (a, b)) in out_poly {
            let (c_i, d_i) = gram_i128.remove(&m).unwrap_or((0, 0));
            let mut re = &a * &c1 - BigInt::from(c_i) * &c2;
            if m.0 == m.1 {
                re -= BigInt::from(mono_multinom(m.0)) * &c3;
            }
            let im = &b * &c1 - BigInt::from(d_i) * &c2;
            total_abs += re.abs() + im.abs();
        }
        for (m, (c_i, d_i)) in gram_i128 {
            let mut re = -(BigInt::from(c_i) * &c2);
            if m.0 == m.1 {
                re -= BigInt::from(mono_multinom(m.0)) * &c3;
            }
            let im = -(BigInt::from(d_i) * &c2);
            total_abs += re.abs() + im.abs();
        }
    }

    let penalty = BigRational::new(total_abs, common_den);
    let lower_exact = &bound - &penalty - &basis_err;
    let out_scale = BigInt::from(10u32).pow(17);
    let k = div_floor_bigint(&(lower_exact.numer() * &out_scale), lower_exact.denom());
    let lower = BigRational::new(k, out_scale);

    Ok(FactorReplayResult {
        uv: [u, v],
        lower,
        alpha,
        card_sha256,
        coeff_error_upper: penalty,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mono_nibble_overflow_and_order_bounds_rejected() {
        assert_eq!(
            mono_from_indices(&[0; 15]).expect("15 fits in 4-bit nibble"),
            15
        );
        assert!(
            mono_from_indices(&[0; 16]).is_err(),
            "16 identical indices must fail closed before 4-bit nibble overflow"
        );
        assert!(mono_from_indices(&[5; 16]).is_err());

        let mut reader = FastJsonReader::new(b"[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]");
        assert!(
            reader.parse_mono_indices().is_err(),
            "parse_mono_indices must reject 16 repeated indices"
        );

        let evil_card = br#"{"degree_per_side":1,"scale":1,"construction_bound":"0","blocks":[{"monomials":[[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[]]],"upper":[[1,0]]}]}"#;
        assert!(
            parse_gram_json_direct(evil_card).is_err(),
            "parse_gram_json_direct must reject nibble-overflow monomial"
        );

        let zero_rays = [[ScaleZ::ZERO; 6]; 18];
        assert!(target_coefficients_from_clock_rays(&zero_rays, 1, ScaleR::ZERO).is_err());
        assert!(target_coefficients_from_clock_rays(&zero_rays, 5, ScaleR::ZERO).is_err());
    }

    #[test]
    fn fast_json_reader_rejects_leading_zeros_deep_nesting_and_preserves_utf8() {
        for bad in [b"0123".as_slice(), b"-01", b"-0123", b"00"] {
            let mut r = FastJsonReader::new(bad);
            assert!(
                r.parse_i128().is_err(),
                "expected leading-zero error for {:?}",
                std::str::from_utf8(bad)
            );
        }
        assert_eq!(FastJsonReader::new(b"0").parse_i128().unwrap(), 0);
        assert_eq!(FastJsonReader::new(b"-0").parse_i128().unwrap(), 0);
        assert_eq!(FastJsonReader::new(b"-123").parse_i128().unwrap(), -123);

        let deep_arr = format!("{}{}", "[".repeat(300), "]".repeat(300));
        let err = FastJsonReader::new(deep_arr.as_bytes())
            .skip_value(0)
            .expect_err("300-deep array must fail depth check");
        assert!(
            err.contains("depth"),
            "depth error message expected, got: {err}"
        );

        let shallow_arr = b"[[1, 2], {\"k\": [true, null]}]";
        assert!(FastJsonReader::new(shallow_arr).skip_value(0).is_ok());

        let utf8_raw = "α\\nβ";
        assert_eq!(unescape_json_string(utf8_raw.as_bytes()).unwrap(), "α\nβ");
        let utf8_quoted = format!("\"{utf8_raw}\"");
        assert_eq!(
            FastJsonReader::new(utf8_quoted.as_bytes())
                .parse_string()
                .unwrap(),
            "α\nβ"
        );
        assert!(unescape_json_string(&[0xff, b'\\', b'n']).is_err());
    }
}
