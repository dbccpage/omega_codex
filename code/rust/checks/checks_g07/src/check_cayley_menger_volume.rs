//! Exact finite check: Cayley-Menger determinants and Gram leading minors of metric
//! simplices, computed from squared-length tables over the rationals, with a refusal of
//! degenerate tables. Port of the former `scripts/check_cayley_menger_volume.py`.
//!
//! What is recomputed (exact rationals only; each determinant by two code paths, fraction
//! Gaussian elimination and the Leibniz permutation sum, which must agree):
//!  1. Regular unit 4-simplex: the 6x6 Cayley-Menger determinant is -5 and
//!     V4^2 = (-1)^(n+1) det / (2^n (n!)^2) = 5/9216 with n = 4.
//!  2. Scaling every squared length by s multiplies the 4-simplex determinant by s^4
//!     (s = 4, 9, 1/4); the signs of the Gram leading minors do not change.
//!  3. Gram matrix at vertex 0, G_ab = (l_0a + l_0b - l_ab) / 2: leading minors
//!     1, 3/4, 1/2, 5/16 for the regular unit 4-simplex; det CM = (-1)^(n+1) 2^n det G and
//!     det G = (n!)^2 V^2 on every admitted fixture.
//!  4. Corner tetrahedron: determinant 8 = 288 (1/6)^2. Triangle 9, 16, 25: -det = 576.
//!     Collinear 1, 4, 9: determinant 0. Unit triangle: determinant -3.
//!  5. The integers -5, -16, 0 of MssnSimplicialGauge.lean (supplied there, not computed):
//!     the three 4-simplices are built from coordinates here, their determinants computed,
//!     and compared with the integers read from that file.
//!  6. The sign test of that file (det < 0) is only necessary: a table with positive
//!     squared lengths and an indefinite Gram matrix gives det CM = -784 < 0 and is
//!     refused here by its second leading minor (-7).
//!
//! Admission: Sylvester's criterion is taken as given, not shown here; with it, all
//! leading minors positive is the embeddability test for the stated squared lengths.
//!
//! Refusal controls (each must be refused with its code): collapsed edge 01, triangle
//! inequality violation 1, 1, 9 and the sign-only table (R_GRAM_NOT_POSITIVE); a missing
//! squared length (R_INCOMPLETE_TABLE); a negative squared length (R_NEGATIVE_LENGTH; a
//! zero squared length is left to the Gram test); an entry that is not an exact rational
//! (R_NOT_EXACT; the Python script injected a float, here an [`Entry::Inexact`]); a
//! supplied determinant +3 for the unit triangle and -4 for the regular 4-simplex
//! (R_SUPPLIED_DET_MISMATCH); an atlas file whose integers differ (R_ATLAS_FIXTURE).
//!
//! Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120 (notebooks
//! 01_four_simplex_volume, lesson_200_24, lesson_300_10, lesson_300_06; the first does not
//! run at the pin, so every value is computed here). Omega references:
//! atlas/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/lean4/
//! MssnSimplicialGauge.lean and the atlas control wdp_appm_t2 (unit triangle -3).
//!
//! A pass shows: the listed determinants and minors for these declared tables, agreement
//! of two determinant algorithms, agreement with the three atlas integers, and every
//! refusal. A pass does not show: Sylvester's criterion, any statement for tables not
//! listed, a curved 4-manifold, or any continuum field equation. DAG node DER-53 is the
//! attachment; IMG-08 is context only and is not discharged.
//!
//! AuthorityEffect: None; finite rational check.

use crate::pyjson::{obj, Style, J};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const SOURCE: &str = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120";
pub const ATLAS_LEAN: &str =
    "atlas/archive/020_finite_obstruction_calculus/010_pregenesis_to_minimal_symbol_systems/lean4/MssnSimplicialGauge.lean";
pub const ATLAS_DEFS: [(&str, &str); 3] = [
    ("regularUnit4Simplex", "regular"),
    ("orthogonalEuclidean4Simplex", "orthogonal"),
    ("degenerate4Simplex", "flattened"),
];

pub type Q = BigRational;
pub type Edge = (usize, usize);

/// A refusal with its code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub code: &'static str,
    pub detail: String,
}

fn require(cond: bool, code: &'static str, detail: impl FnOnce() -> String) -> Result<(), Refusal> {
    if cond {
        Ok(())
    } else {
        Err(Refusal { code, detail: detail() })
    }
}

/// A supplied table entry: an exact rational, or something else (kept as its text).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    Exact(Q),
    Inexact(String),
}

pub type Table = BTreeMap<Edge, Entry>;
pub type ExactTable = BTreeMap<Edge, Q>;

pub fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

pub fn ratio(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

pub fn exact(v: &Entry) -> Result<Q, Refusal> {
    match v {
        Entry::Exact(x) => Ok(x.clone()),
        Entry::Inexact(text) => Err(Refusal { code: "R_NOT_EXACT", detail: text.clone() }),
    }
}

// ------------------------------------------------------------------ determinants

pub fn det_gauss(matrix: &[Vec<Q>]) -> Q {
    let mut rows: Vec<Vec<Q>> = matrix.to_vec();
    let n = rows.len();
    let mut out = Q::one();
    for col in 0..n {
        let Some(piv) = (col..n).find(|&r| !rows[r][col].is_zero()) else {
            return Q::zero();
        };
        if piv != col {
            rows.swap(col, piv);
            out = -out;
        }
        out *= &rows[col][col];
        for r in col + 1..n {
            let fac = &rows[r][col] / &rows[col][col];
            if !fac.is_zero() {
                let pivot_row = rows[col].clone();
                for (a, b) in rows[r].iter_mut().zip(&pivot_row) {
                    *a = &*a - &fac * b;
                }
            }
        }
    }
    out
}

pub fn perm_sign(p: &[usize]) -> i64 {
    let mut sign = 1;
    let mut seen = vec![false; p.len()];
    for i in 0..p.len() {
        if !seen[i] {
            let (mut j, mut length) = (i, 0);
            while !seen[j] {
                seen[j] = true;
                j = p[j];
                length += 1;
            }
            if length % 2 == 0 {
                sign = -sign;
            }
        }
    }
    sign
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if !cur.contains(&i) {
                cur.push(i);
                go(n, cur, out);
                cur.pop();
            }
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), &mut out);
    out
}

pub fn det_leibniz(matrix: &[Vec<Q>]) -> Q {
    let n = matrix.len();
    let mut total = Q::zero();
    for p in permutations(n) {
        let mut prod = q(perm_sign(&p));
        for i in 0..n {
            prod *= &matrix[i][p[i]];
            if prod.is_zero() {
                break;
            }
        }
        total += prod;
    }
    total
}

/// The determinant by both paths; refused when they disagree.
pub fn det(matrix: &[Vec<Q>]) -> Result<Q, Refusal> {
    let (a, b) = (det_gauss(matrix), det_leibniz(matrix));
    require(a == b, "R_DET_PATHS_DISAGREE", || format!("{a} != {b}"))?;
    Ok(a)
}

// ------------------------------------------------------------------ tables

pub fn edges(n_vertices: usize) -> Vec<Edge> {
    let mut out = Vec::new();
    for i in 0..n_vertices {
        for j in i + 1..n_vertices {
            out.push((i, j));
        }
    }
    out
}

/// Admit a squared-length table on vertices 0..n-1, keyed (i, j) with i < j.
pub fn admit_table(n_vertices: usize, squared: &Table) -> Result<ExactTable, Refusal> {
    let mut out = ExactTable::new();
    for (key, v) in squared {
        out.insert(*key, exact(v)?);
    }
    let es = edges(n_vertices);
    for e in &es {
        require(out.contains_key(e), "R_INCOMPLETE_TABLE", || format!("{e:?}"))?;
        require(!out[e].is_negative(), "R_NEGATIVE_LENGTH", || format!("{e:?}"))?;
    }
    require(out.len() == es.len(), "R_INCOMPLETE_TABLE", String::new)?;
    Ok(out)
}

fn sq(table: &ExactTable, a: usize, b: usize) -> Q {
    if a == b {
        Q::zero()
    } else {
        table[&(a.min(b), a.max(b))].clone()
    }
}

pub fn cm_matrix(n_vertices: usize, table: &ExactTable) -> Vec<Vec<Q>> {
    let size = n_vertices + 1;
    let mut m = vec![vec![Q::zero(); size]; size];
    for i in 1..size {
        m[0][i] = Q::one();
        m[i][0] = Q::one();
    }
    for a in 0..n_vertices {
        for b in 0..n_vertices {
            m[a + 1][b + 1] = sq(table, a, b);
        }
    }
    m
}

pub fn cm_det(n_vertices: usize, squared: &Table) -> Result<Q, Refusal> {
    det(&cm_matrix(n_vertices, &admit_table(n_vertices, squared)?))
}

pub fn gram(n_vertices: usize, table: &ExactTable) -> Vec<Vec<Q>> {
    (1..n_vertices)
        .map(|a| (1..n_vertices).map(|b| (sq(table, 0, a) + sq(table, 0, b) - sq(table, a, b)) / q(2)).collect())
        .collect()
}

pub fn leading_minors(g: &[Vec<Q>]) -> Result<Vec<Q>, Refusal> {
    (1..=g.len()).map(|k| det(&g[..k].iter().map(|row| row[..k].to_vec()).collect::<Vec<_>>())).collect()
}

pub fn factorial(n: usize) -> i64 {
    (2..=n as i64).product()
}

/// (-1)^(n+1)
fn sign(n: usize) -> Q {
    q(if (n + 1) % 2 == 0 { 1 } else { -1 })
}

/// 2^n
fn pow2(n: usize) -> Q {
    q(1i64 << n)
}

#[derive(Clone, Debug)]
pub struct Admitted {
    pub det: Q,
    pub minors: Vec<Q>,
    pub volume_squared: Q,
    pub gram_det: Q,
}

/// Refuse a degenerate table; return determinant, minors and V^2 for an admitted one.
pub fn admit_simplex(n_vertices: usize, squared: &Table) -> Result<Admitted, Refusal> {
    let table = admit_table(n_vertices, squared)?;
    let minors = leading_minors(&gram(n_vertices, &table))?;
    for (k, mk) in minors.iter().enumerate() {
        require(mk.is_positive(), "R_GRAM_NOT_POSITIVE", || format!("minor {} = {}", k + 1, mk))?;
    }
    let n = n_vertices - 1;
    let d = det(&cm_matrix(n_vertices, &table))?;
    let v2 = sign(n) * &d / (pow2(n) * q(factorial(n) * factorial(n)));
    let gram_det = minors.last().expect("at least two vertices").clone();
    Ok(Admitted { det: d, minors, volume_squared: v2, gram_det })
}

pub fn from_points(points: &[&[i64]]) -> Table {
    let mut out = Table::new();
    for (i, j) in edges(points.len()) {
        let d2: i64 = points[i].iter().zip(points[j]).map(|(a, b)| (a - b) * (a - b)).sum();
        out.insert((i, j), Entry::Exact(q(d2)));
    }
    out
}

pub fn uniform(n_vertices: usize, value: i64) -> Table {
    edges(n_vertices).into_iter().map(|e| (e, Entry::Exact(q(value)))).collect()
}

pub fn table_of(rows: &[(Edge, i64)]) -> Table {
    rows.iter().map(|(e, v)| (*e, Entry::Exact(q(*v)))).collect()
}

pub fn check_supplied(n_vertices: usize, squared: &Table, supplied: i64) -> Result<Q, Refusal> {
    let d = cm_det(n_vertices, squared)?;
    require(q(supplied) == d, "R_SUPPLIED_DET_MISMATCH", || format!("supplied {supplied}, computed {d}"))?;
    Ok(d)
}

// ------------------------------------------------------------------ fixtures

pub fn regular() -> Table {
    uniform(5, 1)
}
pub fn orthogonal() -> Table {
    from_points(&[&[0, 0, 0, 0], &[1, 0, 0, 0], &[0, 1, 0, 0], &[0, 0, 1, 0], &[0, 0, 0, 1]])
}
pub fn flattened() -> Table {
    from_points(&[&[0, 0, 0, 0], &[1, 0, 0, 0], &[0, 1, 0, 0], &[0, 0, 1, 0], &[1, 1, 1, 0]])
}
pub fn corner() -> Table {
    from_points(&[&[0, 0, 0], &[1, 0, 0], &[0, 1, 0], &[0, 0, 1]])
}
fn triangle_9_16_25() -> Table {
    table_of(&[((0, 1), 9), ((0, 2), 16), ((1, 2), 25)])
}

/// Positive squared lengths, Gram = blocks [[1,4],[4,9]] twice (det 49 > 0, indefinite).
pub fn sign_only_table() -> Table {
    let g = [[1i64, 4, 0, 0], [4, 9, 0, 0], [0, 0, 1, 4], [0, 0, 4, 9]];
    let mut t = Table::new();
    for a in 1..5 {
        t.insert((0, a), Entry::Exact(q(g[a - 1][a - 1])));
    }
    for a in 1..5 {
        for b in a + 1..5 {
            t.insert((a, b), Entry::Exact(q(g[a - 1][a - 1] + g[b - 1][b - 1] - 2 * g[a - 1][b - 1])));
        }
    }
    t
}

/// The integer of `def <name> : CayleyMenger4D := ⟨<integer>⟩` (whitespace free), if present.
fn atlas_value(text: &str, name: &str) -> Option<BigInt> {
    fn ws(s: &str) -> &str {
        s.trim_start()
    }
    let mut from = 0;
    while let Some(pos) = text[from..].find("def") {
        let start = from + pos;
        from = start + 3;
        let rest = &text[start + 3..];
        let after_ws = ws(rest);
        if after_ws.len() == rest.len() {
            continue; // `def` must be followed by whitespace
        }
        let parsed = (|| {
            let s = after_ws.strip_prefix(name)?;
            let s = ws(s).strip_prefix(':')?;
            let s = ws(s).strip_prefix("CayleyMenger4D")?;
            let s = ws(s).strip_prefix(":=")?;
            let s = ws(s).strip_prefix('⟨')?;
            let s = ws(s);
            let digits_from = usize::from(s.starts_with('-'));
            let len = s[digits_from..].chars().take_while(|c| c.is_ascii_digit()).count();
            if len == 0 {
                return None;
            }
            let (number, tail) = s.split_at(digits_from + len);
            ws(tail).strip_prefix('⟩')?;
            number.parse::<BigInt>().ok()
        })();
        if parsed.is_some() {
            return parsed;
        }
    }
    None
}

pub fn read_atlas_fixtures(text: &str) -> Result<BTreeMap<&'static str, BigInt>, Refusal> {
    let mut out = BTreeMap::new();
    for (name, key) in ATLAS_DEFS {
        let v = atlas_value(text, name)
            .ok_or_else(|| Refusal { code: "R_ATLAS_FIXTURE", detail: format!("no value for {name}") })?;
        out.insert(key, v);
    }
    Ok(out)
}

/// The three atlas integers, after comparing them with the determinants computed here.
pub fn atlas_compare(text: &str) -> Result<Vec<(&'static str, BigInt)>, Refusal> {
    let supplied = read_atlas_fixtures(text)?;
    let computed = [
        ("regular", cm_det(5, &regular())?),
        ("orthogonal", cm_det(5, &orthogonal())?),
        ("flattened", cm_det(5, &flattened())?),
    ];
    let mut out = Vec::new();
    for (k, v) in computed {
        require(Q::from_integer(supplied[k].clone()) == v, "R_ATLAS_FIXTURE", || {
            format!("{}: atlas {}, computed {}", k, supplied[k], v)
        })?;
        out.push((k, v.to_integer()));
    }
    Ok(out)
}

// ------------------------------------------------------------------ refusal controls

/// One control: its name, the code it must be refused with (None: must be accepted), and
/// the code it was refused with (None: accepted).
pub type ControlRow = (&'static str, Option<&'static str>, Option<&'static str>);

pub fn refusal_controls(atlas_text: &str) -> Vec<ControlRow> {
    fn raised<T>(r: Result<T, Refusal>) -> Option<&'static str> {
        r.err().map(|e| e.code)
    }
    let mut rows: Vec<ControlRow> = Vec::new();
    let mut collapsed = regular();
    collapsed.insert((0, 1), Entry::Exact(q(0)));
    rows.push(("collapsed_edge_01", Some("R_GRAM_NOT_POSITIVE"), raised(admit_simplex(5, &collapsed))));
    rows.push((
        "triangle_inequality_1_1_9",
        Some("R_GRAM_NOT_POSITIVE"),
        raised(admit_simplex(3, &table_of(&[((0, 1), 1), ((0, 2), 1), ((1, 2), 9)]))),
    ));
    rows.push(("sign_only_table", Some("R_GRAM_NOT_POSITIVE"), raised(admit_simplex(5, &sign_only_table()))));
    let mut missing = regular();
    missing.remove(&(2, 4));
    rows.push(("missing_length", Some("R_INCOMPLETE_TABLE"), raised(admit_simplex(5, &missing))));
    let mut neg = regular();
    neg.insert((1, 3), Entry::Exact(q(-1)));
    rows.push(("negative_length", Some("R_NEGATIVE_LENGTH"), raised(admit_simplex(5, &neg))));
    let mut flt = regular();
    flt.insert((0, 4), Entry::Inexact("1.0".to_string()));
    rows.push(("float_entry", Some("R_NOT_EXACT"), raised(admit_simplex(5, &flt))));
    rows.push((
        "supplied_plus_3_unit_triangle",
        Some("R_SUPPLIED_DET_MISMATCH"),
        raised(check_supplied(3, &uniform(3, 1), 3)),
    ));
    rows.push(("supplied_minus_4_regular", Some("R_SUPPLIED_DET_MISMATCH"), raised(check_supplied(5, &regular(), -4))));
    rows.push((
        "atlas_fixture_changed",
        Some("R_ATLAS_FIXTURE"),
        raised(atlas_compare(&atlas_text.replace("⟨-16⟩", "⟨-15⟩"))),
    ));
    rows.push(("supplied_minus_3_unit_triangle_accepted", None, raised(check_supplied(3, &uniform(3, 1), -3))));
    rows
}

// ------------------------------------------------------------------ computation

fn s(x: &Q) -> J {
    J::from(x.to_string())
}

fn strs(xs: &[Q]) -> J {
    J::Arr(xs.iter().map(s).collect())
}

/// Every reported value, as the JSON object the check prints under `results`.
pub fn compute(atlas_text: &str) -> Result<J, Refusal> {
    let reg = admit_simplex(5, &regular())?;
    let mut scaling = Vec::new();
    for sc in [q(4), q(9), ratio(1, 4)] {
        let scaled: Table = regular()
            .into_iter()
            .map(|(e, v)| Ok((e, Entry::Exact(&sc * exact(&v)?))))
            .collect::<Result<_, Refusal>>()?;
        let a = admit_simplex(5, &scaled)?;
        let s4 = &sc * &sc * &sc * &sc;
        scaling.push((
            sc.to_string(),
            obj(vec![
                ("det_ratio", s(&(&a.det / &reg.det))),
                ("s4", s(&s4)),
                ("minor_signs", J::Arr(a.minors.iter().map(|x| J::from(if x.is_positive() { 1 } else { -1 })).collect())),
            ]),
        ));
    }
    let mut identities = Vec::new();
    for (name, n_v, table) in [
        ("regular", 5, regular()),
        ("orthogonal", 5, orthogonal()),
        ("corner", 4, corner()),
        ("unit_triangle", 3, uniform(3, 1)),
        ("triangle_9_16_25", 3, triangle_9_16_25()),
    ] {
        let a = admit_simplex(n_v, &table)?;
        let n = n_v - 1;
        identities.push((
            name,
            obj(vec![
                ("det", s(&a.det)),
                ("volume_squared", s(&a.volume_squared)),
                ("cm_equals_signed_2n_gram", J::from(a.det == sign(n) * pow2(n) * &a.gram_det)),
                (
                    "gram_equals_nfact2_v2",
                    J::from(a.gram_det == q(factorial(n) * factorial(n)) * &a.volume_squared),
                ),
            ]),
        ));
    }
    let sot = sign_only_table();
    let sot_exact = admit_table(5, &sot)?;
    let atlas = atlas_compare(atlas_text)?;
    Ok(obj(vec![
        (
            "regular",
            obj(vec![("det", s(&reg.det)), ("volume_squared", s(&reg.volume_squared)), ("minors", strs(&reg.minors))]),
        ),
        ("scaling", J::Obj(scaling)),
        ("identities", obj(identities)),
        ("corner_det", s(&cm_det(4, &corner())?)),
        ("corner_288_v2", s(&(q(288) * ratio(1, 6) * ratio(1, 6)))),
        ("heron_minus_det", s(&-cm_det(3, &triangle_9_16_25())?)),
        ("collinear_det", s(&cm_det(3, &table_of(&[((0, 1), 1), ((0, 2), 4), ((1, 2), 9)]))?)),
        ("unit_triangle_det", s(&cm_det(3, &uniform(3, 1))?)),
        ("atlas", J::Obj(atlas.into_iter().map(|(k, v)| (k.to_string(), J::Int(v))).collect())),
        (
            "sign_only",
            obj(vec![
                ("det", s(&cm_det(5, &sot)?)),
                ("minors", strs(&leading_minors(&gram(5, &sot_exact))?)),
                ("min_squared_length", s(sot_exact.values().min().expect("a non-empty table"))),
            ]),
        ),
    ]))
}

/// The recorded values `compute` is compared with, plus the number of refused controls.
pub fn expected() -> J {
    let st = |x: &str| J::from(x);
    let scale = |ratio: &str| {
        obj(vec![("det_ratio", st(ratio)), ("s4", st(ratio)), ("minor_signs", J::from(vec![1, 1, 1, 1]))])
    };
    let ident = |det: &str, v2: &str| {
        obj(vec![
            ("det", st(det)),
            ("volume_squared", st(v2)),
            ("cm_equals_signed_2n_gram", J::from(true)),
            ("gram_equals_nfact2_v2", J::from(true)),
        ])
    };
    obj(vec![
        (
            "regular",
            obj(vec![
                ("det", st("-5")),
                ("volume_squared", st("5/9216")),
                ("minors", J::from(vec!["1", "3/4", "1/2", "5/16"])),
            ]),
        ),
        ("scaling", obj(vec![("4", scale("256")), ("9", scale("6561")), ("1/4", scale("1/256"))])),
        (
            "identities",
            obj(vec![
                ("regular", ident("-5", "5/9216")),
                ("orthogonal", ident("-16", "1/576")),
                ("corner", ident("8", "1/36")),
                ("unit_triangle", ident("-3", "3/16")),
                ("triangle_9_16_25", ident("-576", "36")),
            ]),
        ),
        ("corner_det", st("8")),
        ("corner_288_v2", st("8")),
        ("heron_minus_det", st("576")),
        ("collinear_det", st("0")),
        ("unit_triangle_det", st("-3")),
        ("atlas", obj(vec![("regular", J::from(-5)), ("orthogonal", J::from(-16)), ("flattened", J::from(0))])),
        (
            "sign_only",
            obj(vec![
                ("det", st("-784")),
                ("minors", J::from(vec!["1", "-7", "-7", "49"])),
                ("min_squared_length", st("1")),
            ]),
        ),
        ("refusals_refused", J::from(9)),
    ])
}

/// The value with every object's keys sorted, so that objects compare as mappings.
pub fn canon(v: &J) -> J {
    match v {
        J::Arr(a) => J::Arr(a.iter().map(canon).collect()),
        J::Obj(o) => {
            let mut items: Vec<(String, J)> = o.iter().map(|(k, v)| (k.clone(), canon(v))).collect();
            items.sort_by(|a, b| a.0.cmp(&b.0));
            J::Obj(items)
        }
        other => other.clone(),
    }
}

/// Replace the value at a path of object keys (used to mutate an expectation).
pub fn set_path(v: &mut J, path: &[&str], new: J) {
    let J::Obj(o) = v else { panic!("not an object at {path:?}") };
    let slot = o.iter_mut().find(|(k, _)| k == path[0]).unwrap_or_else(|| panic!("no key {}", path[0]));
    if path.len() == 1 {
        slot.1 = new;
    } else {
        set_path(&mut slot.1, &path[1..], new);
    }
}

#[derive(Clone, Debug)]
pub struct Mismatch {
    pub count: String,
    pub got: J,
    pub expected: J,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub ok: bool,
    pub mismatches: Vec<Mismatch>,
    /// The computed values and the refusal rows; an empty object when `compute` was refused.
    pub results: J,
    pub refusals: Vec<ControlRow>,
}

impl Report {
    pub fn to_j(&self) -> J {
        obj(vec![
            ("ok", J::from(self.ok)),
            (
                "mismatches",
                J::Arr(
                    self.mismatches
                        .iter()
                        .map(|m| {
                            obj(vec![
                                ("count", J::from(&m.count)),
                                ("got", m.got.clone()),
                                ("expected", m.expected.clone()),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("label", J::from(LABEL)),
            ("source", J::from(SOURCE)),
            ("results", self.results.clone()),
        ])
    }
}

/// Read the atlas Lean file the fixtures are compared with.
pub fn read_atlas_text() -> Result<String, String> {
    let path = codex_check_common::repo_path(ATLAS_LEAN);
    std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
}

pub fn run_checks(expected: &J, atlas_text: &str) -> Report {
    let mut mism = Vec::new();
    let mut got = match compute(atlas_text) {
        Ok(g) => g,
        Err(r) => {
            return Report {
                ok: false,
                mismatches: vec![Mismatch { count: "compute".into(), got: J::from(r.code), expected: J::Null }],
                results: obj::<&str>(vec![]),
                refusals: Vec::new(),
            }
        }
    };
    let J::Obj(expected_items) = expected else { panic!("the expectation is an object") };
    for (k, e) in expected_items {
        if k == "refusals_refused" {
            continue;
        }
        let g = got.get(k).cloned().unwrap_or(J::Null);
        if canon(&g) != canon(e) {
            mism.push(Mismatch { count: k.clone(), got: g, expected: e.clone() });
        }
    }
    let rows = refusal_controls(atlas_text);
    let mut refused = 0i64;
    for (name, code, raised) in &rows {
        if raised != code {
            mism.push(Mismatch { count: format!("refusal:{name}"), got: J::from(*raised), expected: J::from(*code) });
        } else if code.is_some() {
            refused += 1;
        }
    }
    let want_refused = expected.get("refusals_refused").cloned().unwrap_or(J::Null);
    if J::from(refused) != want_refused {
        mism.push(Mismatch { count: "refusals_refused".into(), got: J::from(refused), expected: want_refused });
    }
    if let J::Obj(o) = &mut got {
        o.push((
            "refusals".to_string(),
            J::Arr(
                rows.iter()
                    .map(|(n, c, r)| obj(vec![("name", J::from(*n)), ("expected", J::from(*c)), ("raised", J::from(*r))]))
                    .collect(),
            ),
        ));
    }
    Report { ok: mism.is_empty(), mismatches: mism, results: got, refusals: rows }
}

/// The text the check prints for a report, and its exit code.
pub fn render(r: &Report) -> (String, i32) {
    (format!("{}\n{}\n", r.to_j().dumps(Style::SORTED), if r.ok { "PASS" } else { "FAIL" }), if r.ok { 0 } else { 1 })
}

pub fn main() -> i32 {
    let text = match read_atlas_text() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    let (out, code) = render(&run_checks(&expected(), &text));
    print!("{out}");
    code
}
