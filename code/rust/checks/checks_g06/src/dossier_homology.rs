//! Exact finite check: rational Betti numbers, integer Smith normal forms and integer chain
//! homology of the eight PFP demo dossiers, as a falsifier of their declared Betti numbers.
//!
//! Data. The eight original dossiers of PFP demos 5, 6, 7 and 9, each a sequence of supplied
//! integer cochain matrices d_k : C^k -> C^{k+1} (one row per (k+1)-cell, one column per
//! k-cell) with its declared Betti numbers, transcribed from the run_v4 request of the source.
//! The transcription lives in `data/dossier_homology_dossiers.json` (compiled in) and is
//! bound by a SHA-256 digest of its canonical JSON, recomputed from the parsed data.
//!
//! What is recomputed (big integers and big rationals only):
//!  1. The boundary law d_{k+1} d_k = 0 on every consecutive pair, before anything else.
//!  2. Ranks over Q by fraction elimination, rational Betti numbers
//!     b_k = dim C^k - rank d_{k-1} - rank d_k, and the comparison with the declared numbers:
//!     four mismatches (Demo 5 planar b1 2 against 0, Demo 5 Kagome b1 4 against 0, Demo 9
//!     claimed 4-manifold b2 2 against 1 and b3 0 against 2; computed 1,0,1,2,1).
//!  3. Integer chain homology. The chain boundaries are the transposes, del_{k+1} = d_k^T.
//!     A Smith normal form U A V = D is computed for each of the 22 boundary matrices and the
//!     certificate is replayed separately (shape, determinants +1 or -1, product, diagonal,
//!     positivity, divisibility). The only torsion is in the Demo 7 torsion carrier
//!     (dimensions 4, 6, 4, 1): free ranks 1, 0, 0, 0 and chain H2 = Z/2. This is integer
//!     CHAIN homology H_2, not cohomology.
//!  4. Homology mod 2 from ranks over GF(2), and its agreement degree by degree with the
//!     count free_k + e_k + e_{k-1} (e_k the number of even invariant factors of del_{k+1}).
//!  5. The rational rank equals the number of nonzero invariant factors for every matrix.
//!
//! Refusal controls (each must be refused with its code): R_NONZERO_BOUNDARY, R_NOT_EXACT
//! (a float entry), R_NOT_INTEGER (a fractional entry), R_RAGGED, R_DIMENSION,
//! R_DATA_DIGEST, R_BETTI_MISMATCH, and the Smith certificate controls
//! R_CERT_NOT_UNIMODULAR, R_CERT_PRODUCT, R_CERT_NOT_DIAGONAL, R_CERT_DIVISIBILITY,
//! R_CERT_SHAPE.
//!
//! Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120,
//! papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/native_dossier_homology/
//! (README.md, run_v4/request.json, run_v4/result.json) and docs/native_dossier_integral/
//! (scope.md, run_v3/result.json); everything is recomputed here.
//!
//! Admissions: the supplied matrices are taken as given (no geometric presentation is
//! checked); transposed cochain maps are read as chain boundaries; coefficients Q, Z, GF(2).
//!
//! A pass shows, for these 8 supplied matrix sequences only: the boundary law, the ranks and
//! Betti numbers, the four declared-number mismatches, the 22 replayed Smith certificates,
//! chain H2 = Z/2 for the torsion carrier, the mod-2 dimensions and every refusal. It shows
//! nothing about a manifold, an intersection form, a cup product, the LP objectives of the
//! demos, or any other complex. Omega attachment: DAG node TFQ-0549; DER-55 is context only.
//!
//! AuthorityEffect: None; finite integer check.

use crate::jobj;
use crate::pyjson::J;
use codex_check_common::sha256_hex;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const SOURCE: &str = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120";
pub const DATA_SHA256: &str = "ffcb27e300a0c2a3c10131d6fc394f9a75e64a7729e2430f77093e0789bab001";
const DOSSIERS_JSON: &str = include_str!("../data/dossier_homology_dossiers.json");

/// A supplied matrix entry before admission. Only `Int` is admitted.
#[derive(Clone, Debug, PartialEq)]
pub enum Entry {
    Int(BigInt),
    Float(f64),
    Frac(BigRational),
}

impl Entry {
    pub fn int(n: i64) -> Entry {
        Entry::Int(BigInt::from(n))
    }
    fn repr(&self) -> String {
        match self {
            Entry::Int(i) => i.to_string(),
            Entry::Float(f) => format!("{f:?}"),
            Entry::Frac(q) => format!("Fraction({}, {})", q.numer(), q.denom()),
        }
    }
}

pub type RawMat = Vec<Vec<Entry>>;
pub type Mat = Vec<Vec<BigInt>>;

/// One dossier: case id, claim location, declared Betti numbers (`"b<k>"` -> value, in the
/// transcription's order) and the supplied cochain matrices d_0, d_1, ...
#[derive(Clone, Debug, PartialEq)]
pub struct Dossier {
    pub case: String,
    pub claim_source: String,
    pub claims: Vec<(String, i64)>,
    pub mats: Vec<RawMat>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub code: String,
    pub detail: String,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.detail.is_empty() {
            write!(f, "{}", self.code)
        } else {
            write!(f, "{}: {}", self.code, self.detail)
        }
    }
}

fn require(cond: bool, code: &str, detail: impl FnOnce() -> String) -> Result<(), Refusal> {
    if cond {
        Ok(())
    } else {
        Err(Refusal { code: code.to_string(), detail: detail() })
    }
}

fn no_detail() -> String {
    String::new()
}

/// The eight transcribed dossiers, parsed from the compiled-in JSON.
pub fn dossiers() -> Vec<Dossier> {
    parse_dossiers(DOSSIERS_JSON).unwrap_or_else(|e| panic!("data/dossier_homology_dossiers.json: {e}"))
}

/// Parse `[[case, claim_source, {"b0": n, ...}, [matrix, ...]], ...]`. A JSON number that is
/// not an integer becomes `Entry::Float`, which admission refuses.
pub fn parse_dossiers(text: &str) -> Result<Vec<Dossier>, Refusal> {
    let schema = |what: &str| Refusal { code: "R_SCHEMA".to_string(), detail: what.to_string() };
    let value: serde_json::Value = serde_json::from_str(text).map_err(|e| schema(&e.to_string()))?;
    let mut out = Vec::new();
    for item in value.as_array().ok_or_else(|| schema("top level is not a list"))? {
        let parts = item.as_array().filter(|p| p.len() == 4).ok_or_else(|| schema("dossier is not a 4-list"))?;
        let case = parts[0].as_str().ok_or_else(|| schema("case id"))?.to_string();
        let claim_source = parts[1].as_str().ok_or_else(|| schema("claim source"))?.to_string();
        let mut claims = Vec::new();
        for (k, v) in parts[2].as_object().ok_or_else(|| schema("claims"))? {
            claims.push((k.clone(), v.as_i64().ok_or_else(|| schema("claim value"))?));
        }
        let mut mats = Vec::new();
        for m in parts[3].as_array().ok_or_else(|| schema("matrices"))? {
            let mut rows = Vec::new();
            for r in m.as_array().ok_or_else(|| schema("matrix"))? {
                let mut row = Vec::new();
                for x in r.as_array().ok_or_else(|| schema("row"))? {
                    let n = x.as_number().ok_or_else(|| schema("entry"))?;
                    row.push(match n.as_i64() {
                        Some(i) => Entry::int(i),
                        None => match n.to_string().parse::<BigInt>() {
                            Ok(big) => Entry::Int(big),
                            Err(_) => Entry::Float(n.as_f64().unwrap_or(f64::NAN)),
                        },
                    });
                }
                rows.push(row);
            }
            mats.push(rows);
        }
        out.push(Dossier { case, claim_source, claims, mats });
    }
    Ok(out)
}

/// SHA-256 of the canonical JSON of the dossiers: compact separators, claim keys sorted.
pub fn data_digest(dossiers: &[Dossier]) -> String {
    let quote = |s: &str| J::s(s).dumps(None, false);
    let mut canon = String::from("[");
    for (n, d) in dossiers.iter().enumerate() {
        if n > 0 {
            canon.push(',');
        }
        canon.push('[');
        canon.push_str(&quote(&d.case));
        canon.push(',');
        canon.push_str(&quote(&d.claim_source));
        canon.push_str(",{");
        let mut claims: Vec<&(String, i64)> = d.claims.iter().collect();
        claims.sort_by(|a, b| a.0.chars().cmp(b.0.chars()));
        for (i, (k, v)) in claims.into_iter().enumerate() {
            if i > 0 {
                canon.push(',');
            }
            canon.push_str(&format!("{}:{}", quote(k), v));
        }
        canon.push_str("},[");
        for (i, m) in d.mats.iter().enumerate() {
            if i > 0 {
                canon.push(',');
            }
            canon.push('[');
            for (j, r) in m.iter().enumerate() {
                if j > 0 {
                    canon.push(',');
                }
                canon.push('[');
                let cells: Vec<String> = r.iter().map(Entry::repr).collect();
                canon.push_str(&cells.join(","));
                canon.push(']');
            }
            canon.push(']');
        }
        canon.push_str("]]");
    }
    canon.push(']');
    sha256_hex(canon.as_bytes())
}

// ------------------------------------------------------------------ admission
/// Integer matrices with consistent dimensions and zero consecutive products; returns the
/// cell dimensions and the admitted integer matrices.
pub fn admit(mats: &[RawMat]) -> Result<(Vec<usize>, Vec<Mat>), Refusal> {
    require(!mats.is_empty(), "R_SCHEMA", no_detail)?;
    let mut out: Vec<Mat> = Vec::new();
    for m in mats {
        require(!m.is_empty(), "R_SCHEMA", no_detail)?;
        require(m.iter().all(|r| r.len() == m[0].len()), "R_RAGGED", no_detail)?;
        let mut rows = Vec::new();
        for r in m {
            let mut row = Vec::new();
            for x in r {
                require(!matches!(x, Entry::Float(_)), "R_NOT_EXACT", || x.repr())?;
                match x {
                    Entry::Int(i) => row.push(i.clone()),
                    _ => return Err(Refusal { code: "R_NOT_INTEGER".to_string(), detail: x.repr() }),
                }
            }
            rows.push(row);
        }
        out.push(rows);
    }
    let mut dims = vec![out[0][0].len()];
    for (k, m) in out.iter().enumerate() {
        let last = *dims.last().expect("dims is nonempty");
        require(m[0].len() == last, "R_DIMENSION", || {
            format!("d_{} has {} columns, C^{} has {} cells", k, m[0].len(), k, last)
        })?;
        dims.push(m.len());
    }
    for k in 0..out.len() - 1 {
        let prod = matmul(&out[k + 1], &out[k]);
        require(prod.iter().all(|r| r.iter().all(|x| x.is_zero())), "R_NONZERO_BOUNDARY", || {
            format!("d_{} d_{}", k + 1, k)
        })?;
    }
    Ok((dims, out))
}

/// `a b`; the caller guarantees that `a` has `b.len()` columns.
pub fn matmul(a: &Mat, b: &Mat) -> Mat {
    let cols = b.first().map_or(0, |r| r.len());
    a.iter()
        .map(|row| (0..cols).map(|j| (0..b.len()).map(|t| &row[t] * &b[t][j]).sum()).collect())
        .collect()
}

pub fn transpose(a: &Mat) -> Mat {
    let cols = a.first().map_or(0, |r| r.len());
    (0..cols).map(|j| a.iter().map(|r| r[j].clone()).collect()).collect()
}

pub fn int_mat(rows: &[&[i64]]) -> Mat {
    rows.iter().map(|r| r.iter().map(|x| BigInt::from(*x)).collect()).collect()
}

// ------------------------------------------------------------------ ranks
fn to_q(m: &Mat) -> Vec<Vec<BigRational>> {
    m.iter().map(|r| r.iter().map(|x| BigRational::from_integer(x.clone())).collect()).collect()
}

/// Rank over Q by exact fraction elimination.
pub fn rank_q(m: &Mat) -> usize {
    let mut rows = to_q(m);
    let cols = rows.first().map_or(0, |r| r.len());
    let mut rank = 0;
    for c in 0..cols {
        let Some(piv) = (rank..rows.len()).find(|&i| !rows[i][c].is_zero()) else { continue };
        rows.swap(rank, piv);
        let pivot_row = rows[rank].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != rank && !row[c].is_zero() {
                let f = &row[c] / &pivot_row[c];
                for (a, b) in row.iter_mut().zip(&pivot_row) {
                    *a = &*a - &f * b;
                }
            }
        }
        rank += 1;
    }
    rank
}

/// Rank over GF(2).
pub fn rank_mod2(m: &Mat) -> usize {
    let mut rows: Vec<Vec<bool>> = m.iter().map(|r| r.iter().map(|x| x.is_odd()).collect()).collect();
    let cols = rows.first().map_or(0, |r| r.len());
    let mut rank = 0;
    for c in 0..cols {
        let Some(piv) = (rank..rows.len()).find(|&i| rows[i][c]) else { continue };
        rows.swap(rank, piv);
        let pivot_row = rows[rank].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != rank && row[c] {
                for (a, b) in row.iter_mut().zip(&pivot_row) {
                    *a ^= *b;
                }
            }
        }
        rank += 1;
    }
    rank
}

// ------------------------------------------------------------------ Smith normal form
pub fn identity(n: usize) -> Mat {
    (0..n).map(|i| (0..n).map(|j| if i == j { BigInt::one() } else { BigInt::zero() }).collect()).collect()
}

struct SmithState {
    d: Mat,
    u: Mat,
    v: Mat,
}

impl SmithState {
    fn swap_rows(&mut self, i: usize, j: usize) {
        self.d.swap(i, j);
        self.u.swap(i, j);
    }
    fn swap_cols(&mut self, i: usize, j: usize) {
        for r in self.d.iter_mut().chain(self.v.iter_mut()) {
            r.swap(i, j);
        }
    }
    /// row dst += k * row src
    fn add_row(&mut self, src: usize, dst: usize, k: &BigInt) {
        for m in [&mut self.d, &mut self.u] {
            let s = m[src].clone();
            for (x, y) in m[dst].iter_mut().zip(&s) {
                *x += k * y;
            }
        }
    }
    /// col dst += k * col src
    fn add_col(&mut self, src: usize, dst: usize, k: &BigInt) {
        for r in self.d.iter_mut().chain(self.v.iter_mut()) {
            let s = r[src].clone();
            r[dst] += k * s;
        }
    }
}

/// Return (U, D, V) with U a V = D, built from elementary integer row and column operations.
/// The result is not trusted: `check_certificate` replays it.
pub fn smith(a: &Mat) -> (Mat, Mat, Mat) {
    let m = a.len();
    let n = a.first().map_or(0, |r| r.len());
    let mut s = SmithState { d: a.clone(), u: identity(m), v: identity(n) };
    let mut t = 0;
    while t < m.min(n) {
        let mut best: Option<(BigInt, usize, usize)> = None;
        for i in t..m {
            for j in t..n {
                if !s.d[i][j].is_zero() {
                    let cand = (s.d[i][j].abs(), i, j);
                    if best.as_ref().map_or(true, |b| cand < *b) {
                        best = Some(cand);
                    }
                }
            }
        }
        let Some((_, i, j)) = best else { break };
        s.swap_rows(t, i);
        s.swap_cols(t, j);
        loop {
            let mut done = true;
            for i in t + 1..m {
                if !s.d[i][t].is_zero() {
                    let q = s.d[i][t].div_floor(&s.d[t][t]);
                    s.add_row(t, i, &-q);
                    if !s.d[i][t].is_zero() {
                        s.swap_rows(t, i);
                        done = false;
                    }
                }
            }
            for j in t + 1..n {
                if !s.d[t][j].is_zero() {
                    let q = s.d[t][j].div_floor(&s.d[t][t]);
                    s.add_col(t, j, &-q);
                    if !s.d[t][j].is_zero() {
                        s.swap_cols(t, j);
                        done = false;
                    }
                }
            }
            if !done {
                continue;
            }
            let mut bad = None;
            'search: for i in t + 1..m {
                for j in t + 1..n {
                    if !s.d[i][j].mod_floor(&s.d[t][t]).is_zero() {
                        bad = Some(i);
                        break 'search;
                    }
                }
            }
            match bad {
                None => break,
                Some(i) => s.add_row(i, t, &BigInt::one()),
            }
        }
        if s.d[t][t].is_negative() {
            for m in [&mut s.d, &mut s.u] {
                for x in m[t].iter_mut() {
                    *x = -&*x;
                }
            }
        }
        t += 1;
    }
    (s.u, s.d, s.v)
}

/// Determinant of a square integer matrix by exact fraction elimination.
pub fn det_int(a: &Mat) -> BigRational {
    let mut rows = to_q(a);
    let n = rows.len();
    let mut out = BigRational::one();
    for c in 0..n {
        let Some(piv) = (c..n).find(|&r| !rows[r][c].is_zero()) else { return BigRational::zero() };
        if piv != c {
            rows.swap(c, piv);
            out = -out;
        }
        out *= &rows[c][c];
        let pivot_row = rows[c].clone();
        for row in rows.iter_mut().skip(c + 1) {
            let f = &row[c] / &pivot_row[c];
            for (x, y) in row.iter_mut().zip(&pivot_row) {
                *x = &*x - &f * y;
            }
        }
    }
    out
}

/// Replay U A V = D without recomputing the Smith form; return the invariant factors.
pub fn check_certificate(a: &Mat, u: &Mat, d: &Mat, v: &Mat) -> Result<Vec<BigInt>, Refusal> {
    let m = a.len();
    let n = a.first().map_or(0, |r| r.len());
    require(
        u.len() == m
            && u.iter().all(|r| r.len() == m)
            && v.len() == n
            && v.iter().all(|r| r.len() == n)
            && d.len() == m
            && d.iter().all(|r| r.len() == n),
        "R_CERT_SHAPE",
        no_detail,
    )?;
    require(det_int(u).abs().is_one() && det_int(v).abs().is_one(), "R_CERT_NOT_UNIMODULAR", no_detail)?;
    require(&matmul(&matmul(u, a), v) == d, "R_CERT_PRODUCT", no_detail)?;
    require(
        (0..m).all(|i| (0..n).all(|j| i == j || d[i][j].is_zero())),
        "R_CERT_NOT_DIAGONAL",
        no_detail,
    )?;
    let diag: Vec<BigInt> = (0..m.min(n)).map(|i| d[i][i].clone()).collect();
    let inv: Vec<BigInt> = diag.iter().filter(|x| !x.is_zero()).cloned().collect();
    require(inv.iter().all(|x| x.is_positive()) && diag[..inv.len()] == inv[..], "R_CERT_DIVISIBILITY", no_detail)?;
    require(
        (0..inv.len().saturating_sub(1)).all(|i| inv[i + 1].mod_floor(&inv[i]).is_zero()),
        "R_CERT_DIVISIBILITY",
        no_detail,
    )?;
    Ok(inv)
}

// ------------------------------------------------------------------ homology
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mismatch {
    pub degree: i64,
    pub declared: i64,
    pub computed: i64,
}

impl Mismatch {
    fn to_j(&self) -> J {
        jobj! { "degree" => self.degree, "declared" => self.declared, "computed" => self.computed }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Analysis {
    pub case: String,
    pub claim_source: String,
    pub dimensions: Vec<i64>,
    pub ranks_q: Vec<i64>,
    pub betti_q: Vec<i64>,
    pub free_ranks: Vec<i64>,
    /// `("H<k>", torsion coefficients of chain H_k)`, only where nonempty.
    pub chain_torsion: Vec<(String, Vec<BigInt>)>,
    pub mod2: Vec<i64>,
    pub uct_agrees: bool,
    pub rank_equals_snf_rank: bool,
    pub certificates: i64,
    pub declared_mismatches: Vec<Mismatch>,
}

impl Analysis {
    pub fn chain_torsion_j(&self) -> J {
        let num = |x: &BigInt| x.to_i128().map_or_else(|| J::from(x), J::Int);
        J::Obj(self.chain_torsion.iter().map(|(k, t)| (k.clone(), J::Arr(t.iter().map(num).collect()))).collect())
    }
    pub fn mismatches_j(&self) -> J {
        J::Arr(self.declared_mismatches.iter().map(Mismatch::to_j).collect())
    }
    pub fn to_j(&self) -> J {
        jobj! {
            "case" => self.case.as_str(),
            "claim_source" => self.claim_source.as_str(),
            "dimensions" => self.dimensions.clone(),
            "ranks_q" => self.ranks_q.clone(),
            "betti_q" => self.betti_q.clone(),
            "free_ranks" => self.free_ranks.clone(),
            "chain_torsion" => self.chain_torsion_j(),
            "mod2" => self.mod2.clone(),
            "uct_agrees" => self.uct_agrees,
            "rank_equals_snf_rank" => self.rank_equals_snf_rank,
            "certificates" => self.certificates,
            "declared_mismatches" => self.mismatches_j(),
        }
    }
}

pub fn analyse(case: &Dossier) -> Result<Analysis, Refusal> {
    let (dims_usize, mats) = admit(&case.mats)?;
    let dims: Vec<i64> = dims_usize.iter().map(|d| *d as i64).collect();
    let top = dims.len() - 1;
    let rq: Vec<i64> = mats.iter().map(|m| rank_q(m) as i64).collect();
    let r2: Vec<i64> = mats.iter().map(|m| rank_mod2(m) as i64).collect();
    // rank d_{k-1} + rank d_k, with ranks outside the sequence read as 0
    let around = |r: &[i64], k: usize| {
        let below = if k >= 1 { r.get(k - 1).copied().unwrap_or(0) } else { 0 };
        below + r.get(k).copied().unwrap_or(0)
    };
    let betti: Vec<i64> = (0..=top).map(|k| dims[k] - around(&rq, k)).collect();
    let mod2: Vec<i64> = (0..=top).map(|k| dims[k] - around(&r2, k)).collect();
    let mut invariants: Vec<Vec<BigInt>> = Vec::new();
    let mut certificates = 0i64;
    for m in &mats {
        let boundary = transpose(m); // del_{k+1} = d_k^T : C_{k+1} -> C_k
        let (u, d, v) = smith(&boundary);
        invariants.push(check_certificate(&boundary, &u, &d, &v)?);
        certificates += 1;
    }
    let rank_agrees = invariants.iter().zip(&rq).all(|(inv, r)| inv.len() as i64 == *r);
    // torsion of H_k from del_{k+1}
    let torsion: Vec<Vec<BigInt>> = (0..=top)
        .map(|k| invariants.get(k).map_or(Vec::new(), |inv| inv.iter().filter(|x| **x > BigInt::one()).cloned().collect()))
        .collect();
    let free = betti.clone();
    let even: Vec<i64> = torsion.iter().map(|t| t.iter().filter(|x| x.is_even()).count() as i64).collect();
    let uct: Vec<i64> = (0..=top).map(|k| free[k] + even[k] + if k > 0 { even[k - 1] } else { 0 }).collect();
    let mut claims = case.claims.clone();
    claims.sort_by(|a, b| a.0.chars().cmp(b.0.chars()));
    let mut mismatches = Vec::new();
    for (key, declared) in claims {
        let k: usize = key.get(1..).and_then(|s| s.parse().ok()).ok_or_else(|| Refusal {
            code: "R_SCHEMA".to_string(),
            detail: format!("claim key {key:?} is not b<degree>"),
        })?;
        let actual = if k <= top { betti[k] } else { 0 };
        if declared != actual {
            mismatches.push(Mismatch { degree: k as i64, declared, computed: actual });
        }
    }
    let chain_torsion =
        torsion.iter().enumerate().filter(|(_, t)| !t.is_empty()).map(|(k, t)| (format!("H{k}"), t.clone())).collect();
    Ok(Analysis {
        case: case.case.clone(),
        claim_source: case.claim_source.clone(),
        dimensions: dims,
        ranks_q: rq,
        betti_q: betti,
        free_ranks: free,
        chain_torsion,
        uct_agrees: mod2 == uct,
        mod2,
        rank_equals_snf_rank: rank_agrees,
        certificates,
        declared_mismatches: mismatches,
    })
}

/// `analyse`, refused with R_BETTI_MISMATCH when a declared Betti number is wrong.
pub fn assert_claims(case: &Dossier) -> Result<Analysis, Refusal> {
    let res = analyse(case)?;
    require(res.declared_mismatches.is_empty(), "R_BETTI_MISMATCH", || res.mismatches_j().dumps(None, false))?;
    Ok(res)
}

/// Digest check first, then `analyse` on every dossier.
pub fn compute(dossiers: &[Dossier]) -> Result<Vec<Analysis>, Refusal> {
    require(data_digest(dossiers) == DATA_SHA256, "R_DATA_DIGEST", no_detail)?;
    dossiers.iter().map(analyse).collect()
}

// ------------------------------------------------------------------ refusal controls
/// One control: name, expected refusal code (`None` = must be accepted), raised code.
pub type ControlRow = (String, Option<String>, Option<String>);

/// Thirteen controls on the transcribed dossiers: twelve must be refused with the stated
/// code, one (the unmodified hollow tetrahedron claims) must be accepted.
pub fn refusal_controls() -> Vec<ControlRow> {
    let all = dossiers();
    let mut rows: Vec<ControlRow> = Vec::new();
    let mut attempt = |name: &str, code: Option<&str>, outcome: Result<(), Refusal>| {
        rows.push((name.to_string(), code.map(str::to_string), outcome.err().map(|r| r.code)));
    };
    let bump = |e: &mut Entry| {
        if let Entry::Int(i) = e {
            *i += 1;
        }
    };

    let hollow = all[2].clone();
    let fused = all[3].clone();
    let mut bad = hollow.clone();
    bump(&mut bad.mats[1][0][0]);
    attempt("nonzero_boundary_product", Some("R_NONZERO_BOUNDARY"), analyse(&bad).map(|_| ()));
    let mut bad = hollow.clone();
    bad.mats[0][0][0] = Entry::Float(-1.0);
    attempt("float_entry", Some("R_NOT_EXACT"), analyse(&bad).map(|_| ()));
    let mut bad = hollow.clone();
    bad.mats[0][0][0] = Entry::Frac(BigRational::new(BigInt::from(1), BigInt::from(2)));
    attempt("fractional_coefficient", Some("R_NOT_INTEGER"), analyse(&bad).map(|_| ()));
    let mut bad = hollow.clone();
    bad.mats[0][2].pop();
    attempt("ragged_matrix", Some("R_RAGGED"), analyse(&bad).map(|_| ()));
    let mut bad = all[7].clone();
    bad.mats.remove(1);
    attempt("dropped_degree", Some("R_DIMENSION"), analyse(&bad).map(|_| ()));
    let mut changed = all.clone();
    if let Entry::Int(i) = &mut changed[5].mats[2][0][0] {
        *i = -&*i;
    }
    attempt("changed_transcription", Some("R_DATA_DIGEST"), compute(&changed).map(|_| ()));
    let mut bad = hollow.clone();
    for claim in bad.claims.iter_mut().filter(|c| c.0 == "b0") {
        claim.1 = 999;
    }
    attempt("false_betti_claim", Some("R_BETTI_MISMATCH"), assert_claims(&bad).map(|_| ()));
    attempt("hollow_tetrahedron_claims_accepted", None, assert_claims(&hollow).map(|_| ()));

    // The pristine dossiers are admissible; a failure here is itself reported as a refusal.
    let first_boundary = |d: &Dossier| admit(&d.mats).map(|(_, mats)| transpose(&mats[0]));
    match (first_boundary(&hollow), first_boundary(&fused)) {
        (Ok(a), Ok(other)) => {
            let (u, d, v) = smith(&a);
            let mut sing = u.clone();
            for x in sing[0].iter_mut() {
                *x = BigInt::zero();
            }
            attempt("cert_singular_basis", Some("R_CERT_NOT_UNIMODULAR"), check_certificate(&a, &sing, &d, &v).map(|_| ()));
            let mut dmg = d.clone();
            dmg[0][0] += 1;
            attempt("cert_damaged_diagonal", Some("R_CERT_PRODUCT"), check_certificate(&a, &u, &dmg, &v).map(|_| ()));
            let b = int_mat(&[&[1, 1], &[0, 1]]);
            attempt(
                "cert_not_diagonal",
                Some("R_CERT_NOT_DIAGONAL"),
                check_certificate(&b, &identity(2), &b, &identity(2)).map(|_| ()),
            );
            let c = int_mat(&[&[2, 0], &[0, 3]]);
            attempt(
                "cert_divisibility_order",
                Some("R_CERT_DIVISIBILITY"),
                check_certificate(&c, &identity(2), &c, &identity(2)).map(|_| ()),
            );
            attempt("cert_for_other_carrier", Some("R_CERT_SHAPE"), check_certificate(&other, &u, &d, &v).map(|_| ()));
        }
        (Err(r), _) | (_, Err(r)) => attempt("cert_controls_setup", None, Err(r)),
    }
    rows
}

/// The expected values the run is compared against.
pub fn expected() -> J {
    let lists = |rows: &[&[i64]]| J::Arr(rows.iter().map(|r| J::from(r.to_vec())).collect());
    let mm = |degree: i64, declared: i64, computed: i64| Mismatch { degree, declared, computed }.to_j();
    let none = || J::Arr(vec![]);
    let empty = || J::Obj(vec![]);
    jobj! {
        "betti_q" => lists(&[&[1, 0, 0], &[1, 0, 0], &[1, 0, 1], &[1, 0, 2], &[1, 0, 0, 1], &[1, 0, 0, 0],
                             &[1, 0, 0, 0, 1], &[1, 0, 1, 2, 1]]),
        "dimensions" => lists(&[&[4, 5, 2], &[6, 9, 4], &[4, 6, 4], &[5, 9, 7], &[5, 10, 10, 5], &[4, 6, 4, 1],
                                &[6, 15, 20, 15, 6], &[4, 4, 2, 2, 1]]),
        "ranks_q" => lists(&[&[3, 2], &[5, 4], &[3, 3], &[4, 5], &[4, 6, 4], &[3, 3, 1], &[5, 10, 10, 5],
                             &[3, 1, 0, 0]]),
        "mod2" => lists(&[&[1, 0, 0], &[1, 0, 0], &[1, 0, 1], &[1, 0, 2], &[1, 0, 0, 1], &[1, 0, 1, 1],
                          &[1, 0, 0, 0, 1], &[1, 0, 1, 2, 1]]),
        "chain_torsion" => J::Arr(vec![empty(), empty(), empty(), empty(), empty(),
                                       jobj! { "H2" => vec![2] }, empty(), empty()]),
        "declared_mismatches" => J::Arr(vec![
            J::Arr(vec![mm(1, 2, 0)]),
            J::Arr(vec![mm(1, 4, 0)]),
            none(), none(), none(), none(), none(),
            J::Arr(vec![mm(2, 2, 1), mm(3, 0, 2)]),
        ]),
        "certificates_total" => 22,
        "mismatch_total" => 4,
        "refusals_refused" => 12,
    }
}

fn int_key(n: i64) -> J {
    J::Int(n as i128)
}

/// Compare the recomputed values and the refusal controls with `expected`; the report
/// lists every disagreement under `mismatches` and is `ok` exactly when there is none.
pub fn run_checks(expected: &J, dossiers: &[Dossier]) -> J {
    let mut mism: Vec<J> = Vec::new();
    let res = match compute(dossiers) {
        Ok(res) => res,
        Err(r) => {
            return jobj! {
                "ok" => false,
                "mismatches" => J::Arr(vec![jobj! { "count" => "compute", "got" => r.code, "expected" => J::Null }]),
                "label" => LABEL,
                "source" => SOURCE,
                "results" => J::Obj(vec![]),
            };
        }
    };
    let columns: [(&str, fn(&Analysis) -> J); 6] = [
        ("betti_q", |r| J::from(r.betti_q.clone())),
        ("dimensions", |r| J::from(r.dimensions.clone())),
        ("ranks_q", |r| J::from(r.ranks_q.clone())),
        ("mod2", |r| J::from(r.mod2.clone())),
        ("chain_torsion", Analysis::chain_torsion_j),
        ("declared_mismatches", Analysis::mismatches_j),
    ];
    for (key, column) in columns {
        let got = J::Arr(res.iter().map(column).collect());
        if got != expected[key] {
            mism.push(jobj! { "count" => key, "got" => got, "expected" => expected[key].clone() });
        }
    }
    let total: i64 = res.iter().map(|r| r.certificates).sum();
    if int_key(total) != expected["certificates_total"] {
        mism.push(jobj! { "count" => "certificates_total", "got" => total, "expected" => expected["certificates_total"].clone() });
    }
    let mt = res.iter().map(|r| r.declared_mismatches.len() as i64).sum::<i64>();
    if int_key(mt) != expected["mismatch_total"] {
        mism.push(jobj! { "count" => "mismatch_total", "got" => mt, "expected" => expected["mismatch_total"].clone() });
    }
    for r in &res {
        if !(r.uct_agrees && r.rank_equals_snf_rank) {
            mism.push(jobj! { "count" => format!("consistency:{}", r.case), "got" => false, "expected" => true });
        }
    }
    let rows = refusal_controls();
    let mut refused = 0i64;
    for (name, code, raised) in &rows {
        if raised != code {
            mism.push(jobj! { "count" => format!("refusal:{name}"), "got" => raised.clone(), "expected" => code.clone() });
        } else if code.is_some() {
            refused += 1;
        }
    }
    if int_key(refused) != expected["refusals_refused"] {
        mism.push(jobj! { "count" => "refusals_refused", "got" => refused, "expected" => expected["refusals_refused"].clone() });
    }
    jobj! {
        "ok" => mism.is_empty(),
        "mismatches" => J::Arr(mism),
        "label" => LABEL,
        "source" => SOURCE,
        "results" => jobj! {
            "dossiers" => J::Arr(res.iter().map(Analysis::to_j).collect()),
            "refusals" => J::Arr(rows.iter().map(|(n, c, r)| jobj! {
                "name" => n.as_str(), "expected" => c.clone(), "raised" => r.clone()
            }).collect()),
        },
    }
}

/// The text the binary prints (key-sorted JSON report, then PASS or FAIL) and its exit code.
pub fn main_report() -> (String, i32) {
    let r = run_checks(&expected(), &dossiers());
    let ok = r["ok"] == J::Bool(true);
    (format!("{}\n{}", r.dumps(None, true), if ok { "PASS" } else { "FAIL" }), if ok { 0 } else { 1 })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smith_of_a_two_by_two_with_gcd_two() {
        let a = int_mat(&[&[2, 4], &[6, 8]]);
        let (u, d, v) = smith(&a);
        let inv = check_certificate(&a, &u, &d, &v).unwrap();
        assert_eq!(inv, vec![BigInt::from(2), BigInt::from(4)]);
    }

    #[test]
    fn digest_of_the_parsed_data_is_the_recorded_one() {
        assert_eq!(data_digest(&dossiers()), DATA_SHA256);
        assert_eq!(sha256_hex(DOSSIERS_JSON.as_bytes()), DATA_SHA256);
    }

    #[test]
    fn a_json_float_is_refused_at_admission() {
        let parsed = parse_dossiers(r#"[["c","s",{"b0":1},[[[1.5,0]]]]]"#).unwrap();
        assert_eq!(analyse(&parsed[0]).unwrap_err().code, "R_NOT_EXACT");
    }
}
