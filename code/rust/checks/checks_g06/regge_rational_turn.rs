//! Exact finite check: the MSS-005 rational-turn Regge deficit decision, with
//! Sylvester leading minors, the Niven table of rational turns and
//! deficit = 1 - sum of angles.  Replaces `scripts/check_regge_rational_turn.py`.
//!
//! What is recomputed (exact rationals only, angles in turns, a full turn is 1):
//!  1. The stage_005 decision: complete squared lengths on every cell edge,
//!     positive squared lengths, every leading principal minor of each cell's
//!     Gram matrix (based at its first vertex) positive, hinge incidence checked
//!     for every listed cell before any angle, hinge of codimension two, vertex
//!     hinges in triangles only, each apex angle read from
//!     cos^2 = (a + b - c)^2 / (4ab) and the sign of a + b - c, and
//!     deficit = 1 - sum of the angles compared with the declared deficit.
//!  2. The Niven table.  From the admitted list of rational cosines at rational
//!     turns {1, 1/2, 0, -1/2, -1} the table of triangle angles theta in
//!     (0, 1/2) turn with rational cos^2 is derived by
//!     cos^2(theta) = (1 + cos(2 theta)) / 2 and compared with the table ported
//!     from the source (six signed entries and the right angle cos^2 = 0 at 1/4).
//!  3. Fixtures: k unit equilateral triangles around a vertex for k = 1..7 give
//!     deficit (6 - k)/6, compared with `equilateralVertexDeficit sixthTurn k`
//!     of DiscreteGaussBonnet.lean reimplemented here as integer arithmetic; the
//!     boundaries of the unit tetrahedron, octahedron and icosahedron give total
//!     deficit 2 and V - E + F = 2; a mixed star of three equilateral and two
//!     right isosceles triangles is flat; obtuse fixtures (squared sides 1,1,3;
//!     1,2,5; 1,3,7 and a star with one 120-degree triangle) exercise the sign
//!     of cos in the angle key.
//!  4. Two leading-minor countermodels: the source's own negative instance
//!     (Gram determinant 13 > 0, second minor -7) and diag(0, 2, -1) of
//!     ComponentQuantum.lean: leading_minor_trap (leading minors 0, 0, 0, value
//!     -1 on e3), which a non-strict minor test would admit.
//!
//! Admissions: Sylvester's criterion and Niven's list are taken as given;
//! squared lengths are supplied exact rationals; only vertex hinges in triangle
//! cells are decided, anything else is R005_UNSUPPORTED_HINGE, and an angle
//! outside the table is R005_IRRATIONAL_ANGLE, never approximated.  The cell
//! list of a hinge record is taken as supplied: completeness of the star around
//! the hinge is not checked.
//!
//! The Lean files are only searched for four names (`lean_names_present`); no
//! Lean statement is checked here.
//!
//! Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, path
//! pfp/infrastructure/adapters/mssn_research/checkers/stage_005.py with the
//! shared preamble.  No source file is read at run time.  DER-53 decides
//! equilateral (sixth-turn) deficits only; the right-angle, eighth-turn and
//! twelfth-turn rows here have no Lean counterpart.
//!
//! A pass shows: the listed deficits and refusals on these payloads and the
//! agreement of the derived and ported Niven tables.  A pass does not show:
//! Sylvester's or Niven's theorem, curvature for hinges other than vertices of
//! triangles, embeddability of a whole complex (only each cell is tested), or
//! any continuum statement.
//!
//! Payloads are `J` values.  A float is a `J::Num` whose text is not a plain
//! integer (this is what `J::from_serde` yields for a parsed JSON float).
//!
//! AuthorityEffect: None; finite rational check.

use crate::jobj;
use crate::pyjson::J;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const SOURCE: &str = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120";
pub const LEAN_GB: &str = "lean4/WitnessedDifference/DiscreteGaussBonnet.lean";
pub const LEAN_CQ: &str = "lean4/WitnessedDifference/ComponentQuantum.lean";
pub const FIELDS: [&str; 4] = ["cells", "hinges", "squared_lengths", "vertices"];

pub type Q = BigRational;
/// (cos^2, sign of cos) -> angle in turns.
pub type Turns = BTreeMap<(Q, i8), Q>;

pub fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

/// Ported from stage_005._TURNS.
pub fn ported_turns() -> Turns {
    let mut t = Turns::new();
    t.insert((q(1, 4), 1), q(1, 6));
    t.insert((q(1, 4), -1), q(1, 3));
    t.insert((q(1, 2), 1), q(1, 8));
    t.insert((q(1, 2), -1), q(3, 8));
    t.insert((q(3, 4), 1), q(1, 12));
    t.insert((q(3, 4), -1), q(5, 12));
    t
}

/// Admitted (Niven): rational values of cos at rational turns t in [0, 1/2], with t.
pub fn niven() -> Vec<(Q, Q)> {
    vec![(q(1, 1), q(0, 1)), (q(1, 2), q(1, 6)), (q(0, 1), q(1, 4)), (q(-1, 2), q(1, 3)), (q(-1, 1), q(1, 2))]
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub code: &'static str,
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

fn require(cond: bool, code: &'static str, detail: impl FnOnce() -> String) -> Result<(), Refusal> {
    if cond {
        Ok(())
    } else {
        Err(Refusal { code, detail: detail() })
    }
}

fn nodetail() -> String {
    String::new()
}

// ------------------------------------------------------------------ Niven table
/// Triangle angles theta in (0, 1/2) turn with rational cos^2, from the Niven
/// list: the signed table and the right-angle entry (cos^2, theta).
pub fn derived_turns() -> (Turns, Option<(Q, Q)>) {
    let mut table = Turns::new();
    let mut right = None;
    let half = q(1, 2);
    let quarter = q(1, 4);
    for (cos2t, t0) in niven() {
        let cos_sq = (Q::one() + &cos2t) / q(2, 1);
        let both: BTreeSet<Q> = [t0.clone(), Q::one() - &t0].into_iter().collect();
        for two_theta in both {
            let theta = two_theta / q(2, 1);
            if !(theta > Q::zero() && theta < half) {
                continue;
            }
            if theta == quarter {
                right = Some((cos_sq.clone(), theta));
                continue;
            }
            let sign = if theta < quarter { 1 } else { -1 };
            table.insert((cos_sq.clone(), sign), theta);
        }
    }
    (table, right)
}

// ------------------------------------------------------------------ exact linear algebra
/// Determinant by exact Gaussian elimination.
pub fn det(matrix: &[Vec<Q>]) -> Q {
    let mut rows: Vec<Vec<Q>> = matrix.to_vec();
    let n = rows.len();
    let mut out = Q::one();
    for col in 0..n {
        let piv = match (col..n).find(|&r| !rows[r][col].is_zero()) {
            Some(p) => p,
            None => return Q::zero(),
        };
        if piv != col {
            rows.swap(col, piv);
            out = -out;
        }
        out *= &rows[col][col];
        for r in col + 1..n {
            let fac = &rows[r][col] / &rows[col][col];
            let pivot_row = rows[col].clone();
            for (a, b) in rows[r].iter_mut().zip(pivot_row.iter()) {
                *a = &*a - &fac * b;
            }
        }
    }
    out
}

pub fn leading_minors(g: &[Vec<Q>]) -> Vec<Q> {
    (1..=g.len()).map(|k| det(&g[..k].iter().map(|row| row[..k].to_vec()).collect::<Vec<_>>())).collect()
}

/// Every leading principal minor positive (strict) or non-negative (not strict).
pub fn minors_test(g: &[Vec<Q>], strict: bool) -> bool {
    leading_minors(g).iter().all(|x| if strict { x.is_positive() } else { !x.is_negative() })
}

// ------------------------------------------------------------------ payload admission
fn is_plain_integer(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

fn is_float(v: &J) -> bool {
    matches!(v, J::Num(s) if !is_plain_integer(s))
}

fn walk<'a>(value: &'a J, has_float: &mut bool, keys: &mut Vec<&'a str>) {
    match value {
        J::Obj(items) => {
            for (k, v) in items {
                keys.push(k);
                walk(v, has_float, keys);
            }
        }
        J::Arr(items) => {
            for v in items {
                walk(v, has_float, keys);
            }
        }
        leaf => {
            if is_float(leaf) {
                *has_float = true;
            }
        }
    }
}

/// The source's verdict-key pattern, matched case-insensitively from the start of
/// the key: `is_*`, `has_*`, `*_verified`, or one of the listed words.  As in the
/// source (an anchored pattern whose end also matches before one final newline),
/// one trailing newline is ignored and the wildcard does not cross a newline.
pub fn is_verdict_key(key: &str) -> bool {
    let key = key.strip_suffix('\n').unwrap_or(key);
    let low: String = key
        .chars()
        .map(|c| match c {
            '\u{0130}' | '\u{0131}' => 'i',
            '\u{212A}' => 'k',
            '\u{017F}' => 's',
            c => c.to_lowercase().next().unwrap_or(c),
        })
        .collect();
    let one_line = |s: &str| !s.contains('\n');
    if let Some(rest) = low.strip_prefix("is_") {
        if one_line(rest) {
            return true;
        }
    }
    if let Some(rest) = low.strip_prefix("has_") {
        if one_line(rest) {
            return true;
        }
    }
    if let Some(head) = low.strip_suffix("_verified") {
        if one_line(head) {
            return true;
        }
    }
    matches!(
        low.as_str(),
        "verified" | "passes" | "passed" | "valid" | "ok" | "accepted" | "verdict" | "outcome" | "status" | "certified"
    )
}

fn nat(v: &J) -> Result<BigInt, Refusal> {
    let got = match v {
        J::Int(i) if *i >= 0 => Some(BigInt::from(*i)),
        J::Num(s) if is_plain_integer(s) && !s.starts_with('-') => s.parse::<BigInt>().ok(),
        _ => None,
    };
    got.ok_or_else(|| Refusal { code: "R_SCHEMA", detail: format!("{v:?}") })
}

/// An exact rational written `n/d` or `-n/d` (no leading zeros, d positive).
fn rat(v: &J) -> Result<Q, Refusal> {
    let text = match v {
        J::Str(s) => s,
        other => {
            let code = if is_float(other) { "R_NOT_EXACT" } else { "R_SCHEMA" };
            return Err(Refusal { code, detail: format!("{other:?}") });
        }
    };
    let bad = || Refusal { code: "R_SCHEMA", detail: format!("{text:?}") };
    let (neg, body) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.as_str()),
    };
    let (num, den) = body.split_once('/').ok_or_else(bad)?;
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let num_ok = digits(num) && (num == "0" || !num.starts_with('0'));
    let den_ok = digits(den) && !den.starts_with('0');
    if !(num_ok && den_ok) {
        return Err(bad());
    }
    let value = Q::new(num.parse::<BigInt>().map_err(|_| bad())?, den.parse::<BigInt>().map_err(|_| bad())?);
    Ok(if neg { -value } else { value })
}

fn seq(v: &J, n: Option<usize>) -> Result<&[J], Refusal> {
    match v {
        J::Arr(items) if n.map_or(true, |n| items.len() == n) => Ok(items),
        _ => Err(Refusal { code: "R_SCHEMA", detail: String::new() }),
    }
}

fn angle(a: &Q, b: &Q, c: &Q, turns: &Turns) -> Result<Q, Refusal> {
    let num = a + b - c;
    if num.is_zero() {
        return Ok(q(1, 4));
    }
    let cos_sq = &num * &num / (q(4, 1) * a * b);
    let key = (cos_sq, if num.is_positive() { 1 } else { -1 });
    match turns.get(&key) {
        Some(theta) => Ok(theta.clone()),
        None => Err(Refusal { code: "R005_IRRATIONAL_ANGLE", detail: format!("cos^2 = {}", key.0) }),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HingeDeficit {
    pub hinge: Vec<BigInt>,
    pub deficit: Q,
}

fn distinct(items: &[BigInt]) -> bool {
    items.iter().collect::<BTreeSet<_>>().len() == items.len()
}

fn show(vs: &[BigInt]) -> String {
    format!("({})", vs.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", "))
}

/// The decision with the ported table.
pub fn decide(payload: &J) -> Result<Vec<HingeDeficit>, Refusal> {
    decide_with(payload, &ported_turns())
}

/// Return the recomputed deficit per hinge record, or the refusal.  `turns` is
/// the angle table used (a parameter so that a wrong table can be shown to fail).
pub fn decide_with(payload: &J, turns: &Turns) -> Result<Vec<HingeDeficit>, Refusal> {
    let top = match payload {
        J::Obj(items) if !items.is_empty() => items,
        _ => return Err(Refusal { code: "R_EMPTY_INPUT", detail: String::new() }),
    };
    let mut keys = Vec::new();
    let mut has_float = false;
    walk(payload, &mut has_float, &mut keys);
    require(!keys.iter().any(|k| is_verdict_key(k)), "R_VERDICT_FIELD", nodetail)?;
    require(!has_float, "R_NOT_EXACT", nodetail)?;
    require(
        top.iter().all(|(k, _)| FIELDS.contains(&k.as_str())) && FIELDS.iter().all(|f| payload.get(f).is_some()),
        "R_SCHEMA",
        nodetail,
    )?;
    let vertices = seq(&payload["vertices"], None)?.iter().map(nat).collect::<Result<Vec<_>, _>>()?;
    require(distinct(&vertices), "R_SCHEMA", nodetail)?;
    let known: BTreeSet<BigInt> = vertices.iter().cloned().collect();

    let mut lengths: BTreeMap<(BigInt, BigInt), Q> = BTreeMap::new();
    for entry in seq(&payload["squared_lengths"], None)? {
        let entry = seq(entry, Some(3))?;
        let lo = nat(&entry[0])?;
        let hi = nat(&entry[1])?;
        let val = rat(&entry[2])?;
        let key = (lo, hi);
        require(
            key.0 < key.1 && known.contains(&key.0) && known.contains(&key.1) && !lengths.contains_key(&key),
            "R_SCHEMA",
            nodetail,
        )?;
        require(val.is_positive(), "R005_NONPOSITIVE_LENGTH", || format!("({}, {})", key.0, key.1))?;
        lengths.insert(key, val);
    }

    let mut cells: Vec<Vec<BigInt>> = Vec::new();
    for cell in seq(&payload["cells"], None)? {
        let vs = seq(cell, None)?.iter().map(nat).collect::<Result<Vec<_>, _>>()?;
        require(
            vs.len() >= 2 && vs.windows(2).all(|w| w[0] < w[1]) && vs.iter().all(|v| known.contains(v)),
            "R_SCHEMA",
            nodetail,
        )?;
        require(!cells.contains(&vs), "R_SCHEMA", nodetail)?;
        for i in 0..vs.len() {
            for j in i + 1..vs.len() {
                let pair = (vs[i].clone(), vs[j].clone());
                require(lengths.contains_key(&pair), "R005_INCOMPLETE_LENGTHS", || format!("({}, {})", pair.0, pair.1))?;
            }
        }
        cells.push(vs);
    }
    // Every pair asked of `sq` below lies in a declared cell, so it has a length.
    let sq = |a: &BigInt, b: &BigInt| -> Q {
        if a == b {
            Q::zero()
        } else {
            lengths[&(a.min(b).clone(), a.max(b).clone())].clone()
        }
    };
    for vs in &cells {
        let base = &vs[0];
        let rest = &vs[1..];
        let g: Vec<Vec<Q>> =
            rest.iter().map(|a| rest.iter().map(|b| (sq(base, a) + sq(base, b) - sq(a, b)) / q(2, 1)).collect()).collect();
        require(minors_test(&g, true), "R005_INDEFINITE_GRAM", || show(vs))?;
    }

    let mut out = Vec::new();
    for rec in seq(&payload["hinges"], None)? {
        let rec_keys = match rec {
            J::Obj(items) => items,
            _ => return Err(Refusal { code: "R_SCHEMA", detail: String::new() }),
        };
        let wanted = ["cells", "deficit", "hinge"];
        require(
            rec_keys.iter().all(|(k, _)| wanted.contains(&k.as_str())) && wanted.iter().all(|w| rec.get(w).is_some()),
            "R_SCHEMA",
            nodetail,
        )?;
        let hinge = seq(&rec["hinge"], None)?.iter().map(nat).collect::<Result<Vec<_>, _>>()?;
        let mut around: Vec<Vec<BigInt>> = Vec::new();
        for c in seq(&rec["cells"], None)? {
            around.push(seq(c, None)?.iter().map(nat).collect::<Result<Vec<_>, _>>()?);
        }
        let around_distinct = around.iter().collect::<BTreeSet<_>>().len() == around.len();
        require(!around.is_empty() && around_distinct && distinct(&hinge), "R_SCHEMA", nodetail)?;
        for c in &around {
            require(cells.contains(c) && hinge.iter().all(|h| c.contains(h)), "R005_INCIDENCE", || show(c))?;
        }
        for c in &around {
            require(hinge.len() + 2 == c.len(), "R005_HINGE_NOT_CODIM_TWO", || show(c))?;
        }
        require(around.iter().all(|c| c.len() == 3), "R005_UNSUPPORTED_HINGE", nodetail)?;
        let mut total = Q::zero();
        let apex = &hinge[0];
        for c in &around {
            let others: Vec<&BigInt> = c.iter().filter(|v| *v != apex).collect();
            total += angle(&sq(apex, others[0]), &sq(apex, others[1]), &sq(others[0], others[1]), turns)?;
        }
        let deficit = Q::one() - total;
        let declared = rat(&rec["deficit"])?;
        require(declared == deficit, "R005_DEFICIT_MISMATCH", || {
            format!("declared {}, computed {}", rec["deficit"].as_str().unwrap_or(""), deficit)
        })?;
        out.push(HingeDeficit { hinge, deficit });
    }
    Ok(out)
}

// ------------------------------------------------------------------ payload builders
pub fn frac_text(v: &Q) -> String {
    format!("{}/{}", v.numer(), v.denom())
}

fn key_mut<'a>(j: &'a mut J, key: &str) -> &'a mut J {
    match j {
        J::Obj(items) => items.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v).expect("key present"),
        _ => panic!("key_mut on a non-object"),
    }
}

fn arr_mut(j: &mut J) -> &mut Vec<J> {
    match j {
        J::Arr(items) => items,
        _ => panic!("arr_mut on a non-array"),
    }
}

/// `value[key]` of an object, mutable (panics when absent); for building variants.
pub fn field_mut<'a>(j: &'a mut J, key: &str) -> &'a mut J {
    key_mut(j, key)
}

/// The items of an array, mutable (panics on a non-array); for building variants.
pub fn items_mut(j: &mut J) -> &mut Vec<J> {
    arr_mut(j)
}

pub type Face = [i64; 3];

fn sorted_face(f: &Face) -> Face {
    let mut s = *f;
    s.sort();
    s
}

/// Triangle faces; every vertex of a face is a hinge whose cells are its faces.
pub fn payload_from(faces: &[Face], squared: impl Fn(i64, i64) -> i64, deficits: Option<&BTreeMap<i64, Q>>) -> J {
    let verts: BTreeSet<i64> = faces.iter().flat_map(|f| f.iter().copied()).collect();
    let mut edges: BTreeSet<(i64, i64)> = BTreeSet::new();
    for f in faces {
        let s = sorted_face(f);
        edges.extend([(s[0], s[1]), (s[0], s[2]), (s[1], s[2])]);
    }
    let mut cells: Vec<Face> = faces.iter().map(sorted_face).collect();
    cells.sort();
    let mut hinges = Vec::new();
    for &v in &verts {
        let around: Vec<J> = cells.iter().filter(|c| c.contains(&v)).map(|c| J::arr(c.to_vec())).collect();
        let text = match deficits.and_then(|d| d.get(&v)) {
            Some(d) => frac_text(d),
            None => "0/1".to_string(),
        };
        hinges.push(jobj! { "hinge" => vec![v], "cells" => J::Arr(around), "deficit" => text });
    }
    jobj! {
        "vertices" => verts.iter().copied().collect::<Vec<i64>>(),
        "cells" => J::Arr(cells.iter().map(|c| J::arr(c.to_vec())).collect()),
        "squared_lengths" => J::Arr(edges.iter().map(|&(a, b)| {
            J::Arr(vec![J::from(a), J::from(b), J::from(frac_text(&q(squared(a, b), 1)))])
        }).collect()),
        "hinges" => J::Arr(hinges),
    }
}

fn keep_apex_hinge(p: &mut J, deficit: &str) {
    let hinges = arr_mut(key_mut(p, "hinges"));
    hinges.retain(|h| h["hinge"] == J::arr(vec![0i64]));
    key_mut(&mut hinges[0], "deficit").clone_from(&J::from(deficit));
}

/// k unit equilateral triangles around apex 0; only the apex is a hinge.
pub fn star(k: i64) -> J {
    let mut faces: Vec<Face> = (1..=k).map(|i| if k > 1 { [0, i, i % k + 1] } else { [0, 1, 2] }).collect();
    if k == 2 {
        faces = vec![[0, 1, 2], [0, 2, 3]];
    }
    let mut p = payload_from(&faces, |_, _| 1, None);
    keep_apex_hinge(&mut p, &frac_text(&q(6 - k, 6)));
    p
}

pub fn tetrahedron_faces() -> Vec<Face> {
    vec![[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
}

/// Poles 0 and 5; equator 1..4.
pub fn octahedron_faces() -> Vec<Face> {
    let eq = [1, 2, 3, 4];
    let mut f: Vec<Face> = (0..4).map(|i| [0, eq[i], eq[(i + 1) % 4]]).collect();
    f.extend((0..4).map(|i| [5, eq[i], eq[(i + 1) % 4]]));
    f
}

pub fn icosahedron_faces() -> Vec<Face> {
    let up: Vec<i64> = (0..5).map(|i| 1 + i).collect();
    let lo: Vec<i64> = (0..5).map(|i| 6 + i).collect();
    let mut f = Vec::new();
    for i in 0..5 {
        let j = (i + 1) % 5;
        f.extend([[0, up[i], up[j]], [11, lo[i], lo[j]], [up[i], up[j], lo[i]], [up[j], lo[i], lo[j]]]);
    }
    f
}

pub fn platonic(faces: &[Face], deficit: &Q) -> J {
    let verts: BTreeSet<i64> = faces.iter().flat_map(|f| f.iter().copied()).collect();
    let deficits: BTreeMap<i64, Q> = verts.into_iter().map(|v| (v, deficit.clone())).collect();
    payload_from(faces, |_, _| 1, Some(&deficits))
}

const FIVE_STAR: [Face; 5] = [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 1, 5]];

/// Three unit equilateral and two right isosceles triangles around apex 0.
pub fn mixed_star() -> J {
    let mut p = payload_from(&FIVE_STAR, |a, b| if (a, b) == (4, 5) || (a, b) == (1, 5) { 2 } else { 1 }, None);
    keep_apex_hinge(&mut p, "0/1");
    p
}

/// One triangle 0, 1, 2 with squared sides |01| = a, |02| = b, |12| = c; apex 0 a hinge.
pub fn single_triangle(a: i64, b: i64, c: i64, deficit: &str) -> J {
    jobj! {
        "vertices" => vec![0i64, 1, 2],
        "cells" => J::Arr(vec![J::arr(vec![0i64, 1, 2])]),
        "squared_lengths" => J::Arr(vec![
            J::Arr(vec![J::from(0i64), J::from(1i64), J::from(format!("{a}/1"))]),
            J::Arr(vec![J::from(0i64), J::from(2i64), J::from(format!("{b}/1"))]),
            J::Arr(vec![J::from(1i64), J::from(2i64), J::from(format!("{c}/1"))]),
        ]),
        "hinges" => J::Arr(vec![jobj! {
            "hinge" => vec![0i64],
            "cells" => J::Arr(vec![J::arr(vec![0i64, 1, 2])]),
            "deficit" => deficit,
        }]),
    }
}

/// Apex 0, rim 1..5; triangle (0, 1, 2) has |12|^2 = 3 (120 degrees at 0), the four
/// others are unit equilateral.
pub fn obtuse_star() -> J {
    let mut p = payload_from(&FIVE_STAR, |a, b| if (a, b) == (1, 2) { 3 } else { 1 }, None);
    keep_apex_hinge(&mut p, "0/1");
    p
}

fn length_rows(rows: &[(i64, i64, &str)]) -> J {
    J::Arr(rows.iter().map(|&(a, b, t)| J::Arr(vec![J::from(a), J::from(b), J::from(t)])).collect())
}

/// The source's own negative instance: Gram determinant 13, second minor -7.
pub fn own_negative() -> J {
    jobj! {
        "cells" => J::Arr(vec![J::arr(vec![0i64, 1, 2, 3])]),
        "hinges" => J::Arr(vec![]),
        "squared_lengths" => length_rows(&[(0, 1, "9/1"), (0, 2, "1/1"), (0, 3, "9/1"), (1, 2, "2/1"),
                                           (1, 3, "38/1"), (2, 3, "18/1")]),
        "vertices" => vec![0i64, 1, 2, 3],
    }
}

/// DiscreteGaussBonnet.lean: reggeVertexDeficit (6 * sixthTurn) (k * sixthTurn),
/// reimplemented (the Lean definition is not evaluated).
pub fn equilateral_vertex_deficit(sixth_turn: i64, k: i64) -> i64 {
    6 * sixth_turn - k * sixth_turn
}

pub fn euler(faces: &[Face]) -> i64 {
    let verts: BTreeSet<i64> = faces.iter().flat_map(|f| f.iter().copied()).collect();
    let mut edges: BTreeSet<(i64, i64)> = BTreeSet::new();
    for f in faces {
        let s = sorted_face(f);
        edges.extend([(s[0], s[1]), (s[0], s[2]), (s[1], s[2])]);
    }
    verts.len() as i64 - edges.len() as i64 + faces.len() as i64
}

// ------------------------------------------------------------------ refusal controls
/// (name, expected code, raised code).  The last row is an accepted payload.
pub type ControlRow = (&'static str, Option<&'static str>, Option<&'static str>);

pub fn refusal_controls_with(turns: &Turns) -> Vec<ControlRow> {
    let mut rows: Vec<ControlRow> = Vec::new();
    let mut attempt = |name: &'static str, code: Option<&'static str>, p: &J| {
        rows.push((name, code, decide_with(p, turns).err().map(|r| r.code)));
    };

    attempt("own_negative_indefinite_gram", Some("R005_INDEFINITE_GRAM"), &own_negative());
    let mut p = star(5);
    arr_mut(key_mut(&mut p, "squared_lengths")).remove(0);
    attempt("missing_edge_length", Some("R005_INCOMPLETE_LENGTHS"), &p);
    let mut p = star(5);
    arr_mut(&mut arr_mut(key_mut(&mut p, "squared_lengths"))[0])[2] = J::from("0/1");
    attempt("zero_squared_length", Some("R005_NONPOSITIVE_LENGTH"), &p);
    let mut p = star(5);
    arr_mut(key_mut(&mut arr_mut(key_mut(&mut p, "hinges"))[0], "cells")).push(J::arr(vec![1i64, 2, 3]));
    attempt("undeclared_hinge_cell", Some("R005_INCIDENCE"), &p);
    let mut p = star(5);
    *key_mut(&mut p, "hinges") = J::Arr(vec![jobj! {
        "hinge" => vec![0i64, 1], "cells" => J::Arr(vec![J::arr(vec![0i64, 1, 2])]), "deficit" => "0/1",
    }]);
    attempt("edge_hinge_in_triangle", Some("R005_HINGE_NOT_CODIM_TWO"), &p);
    let tet = jobj! {
        "vertices" => vec![0i64, 1, 2, 3],
        "cells" => J::Arr(vec![J::arr(vec![0i64, 1, 2, 3])]),
        "squared_lengths" => length_rows(&[(0, 1, "1/1"), (0, 2, "1/1"), (0, 3, "1/1"), (1, 2, "1/1"),
                                           (1, 3, "1/1"), (2, 3, "1/1")]),
        "hinges" => J::Arr(vec![jobj! {
            "hinge" => vec![0i64, 1], "cells" => J::Arr(vec![J::arr(vec![0i64, 1, 2, 3])]), "deficit" => "0/1",
        }]),
    };
    attempt("edge_hinge_in_tetrahedron", Some("R005_UNSUPPORTED_HINGE"), &tet);
    attempt("irrational_angle_cos2_1_16", Some("R005_IRRATIONAL_ANGLE"), &single_triangle(1, 4, 4, "0/1"));
    let mut p = star(5);
    *key_mut(&mut arr_mut(key_mut(&mut p, "hinges"))[0], "deficit") = J::from("0/1");
    attempt("five_triangles_declared_flat", Some("R005_DEFICIT_MISMATCH"), &p);
    let mut p = star(5);
    arr_mut(&mut arr_mut(key_mut(&mut p, "squared_lengths"))[0])[2] = J::Num("1.0".to_string());
    attempt("float_squared_length", Some("R_NOT_EXACT"), &p);
    let mut p = star(5);
    p.set("is_flat", J::Bool(false));
    attempt("verdict_named_field", Some("R_VERDICT_FIELD"), &p);
    let mut p = star(5);
    p.set("note", J::from("x"));
    attempt("unknown_field", Some("R_SCHEMA"), &p);
    attempt("collinear_triangle_1_1_4", Some("R005_INDEFINITE_GRAM"), &single_triangle(1, 1, 4, "1/2"));
    attempt("star_5_accepted", None, &star(5));
    rows
}

// ------------------------------------------------------------------ computation
#[derive(Debug)]
pub enum Failure {
    Refused(Refusal),
    /// A Lean file could not be read.
    Io(String),
}

impl From<Refusal> for Failure {
    fn from(r: Refusal) -> Failure {
        Failure::Refused(r)
    }
}

fn first_deficit(payload: &J, turns: &Turns) -> Result<Q, Refusal> {
    Ok(decide_with(payload, turns)?[0].deficit.clone())
}

fn frac_list(items: &[Q]) -> J {
    J::Arr(items.iter().map(|x| J::from(frac_text(x))).collect())
}

pub fn compute_with(turns: &Turns) -> Result<J, Failure> {
    let (derived, right) = derived_turns();
    let right = right.expect("the Niven list contains cos = -1 at the half turn");
    let mut stars = Vec::new();
    for k in 1..=7i64 {
        let d = first_deficit(&star(k), turns)?;
        let lean = equilateral_vertex_deficit(1, k);
        stars.push((
            k.to_string(),
            jobj! { "deficit" => frac_text(&d), "lean_sixth_turns" => lean, "agrees" => d == q(lean, 6) },
        ));
    }
    let mut plat = Vec::new();
    for (name, faces, per) in [
        ("tetrahedron", tetrahedron_faces(), q(1, 2)),
        ("octahedron", octahedron_faces(), q(1, 3)),
        ("icosahedron", icosahedron_faces(), q(1, 6)),
    ] {
        let res = decide_with(&platonic(&faces, &per), turns)?;
        let total = res.iter().fold(Q::zero(), |acc, r| acc + &r.deficit);
        plat.push((
            name.to_string(),
            jobj! { "vertices" => res.len(), "total_deficit" => frac_text(&total), "euler" => euler(&faces) },
        ));
    }
    let lean_plat = vec![
        4 * equilateral_vertex_deficit(1, 3),
        6 * equilateral_vertex_deficit(1, 4),
        12 * equilateral_vertex_deficit(1, 5),
    ];
    let rows = |m: [[i64; 3]; 3]| -> Vec<Vec<Q>> { m.iter().map(|r| r.iter().map(|&x| q(x, 1)).collect()).collect() };
    let g = rows([[9, 4, -10], [4, 1, -4], [-10, -4, 9]]);
    let trap = rows([[0, 0, 0], [0, 2, 0], [0, 0, -1]]);
    let e3 = [q(0, 1), q(0, 1), q(1, 1)];
    let mut trap_value = Q::zero();
    for i in 0..3 {
        for j in 0..3 {
            trap_value += &e3[i] * &trap[i][j] * &e3[j];
        }
    }
    let read = |rel: &str| {
        let path = codex_check_common::repo_path(rel);
        std::fs::read_to_string(&path).map_err(|e| Failure::Io(format!("{}: {e}", path.display())))
    };
    let gb_text = read(LEAN_GB)?;
    let cq_text = read(LEAN_CQ)?;
    let mut obtuse = Vec::new();
    for (name, (a, b, c, d)) in [("120", (1, 1, 3, "2/3")), ("135", (1, 2, 5, "5/8")), ("150", (1, 3, 7, "7/12"))] {
        obtuse.push((name.to_string(), J::from(frac_text(&first_deficit(&single_triangle(a, b, c, d), turns)?))));
    }
    let names_present = ["def equilateralVertexDeficit", "obl_r03_zero_cochain_curvature_with_positive_regge_deficit",
                         "platonic_triangulated_gauss_bonnet"]
        .iter()
        .all(|n| gb_text.contains(n))
        && cq_text.contains("theorem leading_minor_trap");
    Ok(jobj! {
        "niven_table_agrees" => &derived == turns,
        "right_angle" => vec![frac_text(&right.0), frac_text(&right.1)],
        "stars" => J::Obj(stars),
        "platonic" => J::Obj(plat),
        "lean_platonic_sixth_turns" => lean_plat,
        "mixed_star_deficit" => frac_text(&first_deficit(&mixed_star(), turns)?),
        "obtuse" => J::Obj(obtuse),
        "obtuse_star_deficit" => frac_text(&first_deficit(&obtuse_star(), turns)?),
        "own_negative" => jobj! { "gram_det" => frac_text(&det(&g)), "minors" => frac_list(&leading_minors(&g)) },
        "trap" => jobj! {
            "minors" => frac_list(&leading_minors(&trap)),
            "nonstrict_admits" => minors_test(&trap, false),
            "strict_admits" => minors_test(&trap, true),
            "value_on_e3" => trap_value.to_integer().to_i128().map(J::Int).unwrap_or(J::Null),
        },
        "lean_names_present" => names_present,
    })
}

/// The values a pass requires.
pub fn expected() -> J {
    let stars: Vec<(String, J)> = (1..=7i64)
        .map(|k| {
            (k.to_string(), jobj! { "deficit" => frac_text(&q(6 - k, 6)), "lean_sixth_turns" => 6 - k, "agrees" => true })
        })
        .collect();
    let solid = |v: i64| jobj! { "vertices" => v, "total_deficit" => "2/1", "euler" => 2 };
    jobj! {
        "niven_table_agrees" => true,
        "right_angle" => vec!["0/1", "1/4"],
        "stars" => J::Obj(stars),
        "platonic" => jobj! { "tetrahedron" => solid(4), "octahedron" => solid(6), "icosahedron" => solid(12) },
        "lean_platonic_sixth_turns" => vec![12, 12, 12],
        "mixed_star_deficit" => "0/1",
        "obtuse" => jobj! { "120" => "2/3", "135" => "5/8", "150" => "7/12" },
        "obtuse_star_deficit" => "0/1",
        "own_negative" => jobj! { "gram_det" => "13/1", "minors" => vec!["9/1", "-7/1", "13/1"] },
        "trap" => jobj! {
            "minors" => vec!["0/1", "0/1", "0/1"], "nonstrict_admits" => true, "strict_admits" => false,
            "value_on_e3" => -1,
        },
        "lean_names_present" => true,
        "refusals_refused" => 12,
    }
}

/// Equality of JSON values that ignores the order of object keys.
pub fn json_eq(a: &J, b: &J) -> bool {
    match (a, b) {
        (J::Obj(x), J::Obj(y)) => x.len() == y.len() && x.iter().all(|(k, v)| b.get(k).is_some_and(|w| json_eq(v, w))),
        (J::Arr(x), J::Arr(y)) => x.len() == y.len() && x.iter().zip(y).all(|(v, w)| json_eq(v, w)),
        _ => a == b,
    }
}

pub fn run_checks() -> Result<J, String> {
    run_checks_with(&expected(), &ported_turns())
}

/// Compare the computation and the refusal controls with `expected`.  `Err` only
/// when a Lean file cannot be read.
pub fn run_checks_with(expected: &J, turns: &Turns) -> Result<J, String> {
    let mut got = match compute_with(turns) {
        Ok(got) => got,
        Err(Failure::Io(e)) => return Err(e),
        Err(Failure::Refused(r)) => {
            return Ok(jobj! {
                "ok" => false,
                "mismatches" => J::Arr(vec![jobj! { "count" => "compute", "got" => r.code, "expected" => J::Null }]),
                "label" => LABEL,
                "source" => SOURCE,
                "results" => J::Obj(vec![]),
            });
        }
    };
    let mut mism = Vec::new();
    for (k, e) in expected.as_obj().unwrap_or(&[]) {
        if k == "refusals_refused" {
            continue;
        }
        let have = got.get(k).cloned().unwrap_or(J::Null);
        if !json_eq(&have, e) {
            mism.push(jobj! { "count" => k, "got" => have, "expected" => e.clone() });
        }
    }
    let rows = refusal_controls_with(turns);
    let mut refused = 0i64;
    for (name, code, raised) in &rows {
        if raised != code {
            mism.push(jobj! { "count" => format!("refusal:{name}"), "got" => *raised, "expected" => *code });
        } else if code.is_some() {
            refused += 1;
        }
    }
    let want_refused = expected["refusals_refused"].clone();
    if want_refused != J::from(refused) {
        mism.push(jobj! { "count" => "refusals_refused", "got" => refused, "expected" => want_refused });
    }
    got.set(
        "refusals",
        J::Arr(rows.iter().map(|(n, c, r)| jobj! { "name" => *n, "expected" => *c, "raised" => *r }).collect()),
    );
    Ok(jobj! {
        "ok" => mism.is_empty(), "mismatches" => J::Arr(mism), "label" => LABEL, "source" => SOURCE, "results" => got,
    })
}

/// Print the report (one line, sorted keys) and PASS or FAIL; the exit status.
pub fn main_with(out: &mut dyn Write) -> i32 {
    match run_checks() {
        Ok(r) => {
            let ok = r["ok"] == J::Bool(true);
            let _ = writeln!(out, "{}", r.dumps(None, true));
            let _ = writeln!(out, "{}", if ok { "PASS" } else { "FAIL" });
            if ok {
                0
            } else {
                1
            }
        }
        Err(e) => {
            eprintln!("FileNotFoundError: {e}");
            1
        }
    }
}
