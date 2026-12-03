//! Exact check of contextual fraction (CF) against minimal negative mass (N_min) on
//! Bell-type tables. Every figure printed is labelled FINITE_COMPUTATION.
//!
//! Sources (read-only references, reconstructed from stated formulas; no legacy data file is
//! loaded):
//! - CW 15df75f8c153e30a7f5902447fef7e310ed10b2d, paper 003 (bell positive extensions and
//!   projection residuals): code/bell_certificates.py, Theorem 19 (five settings per party,
//!   state Phi+, directions given below), and the supplied reproduce_findings.py
//!   (`contextual_fraction_is_not_general_l1_half`).
//! - LGGR 0b026fac77076df047bcc77f2dfd6533d9e91f11, paper lggr_vii: code/lggr_vii_core.py,
//!   lean4/LggrVII.lean. The legacy CF and N_min values are hard-coded there; here they are
//!   computed by exact simplex.
//!
//! Definitions.
//! - A table is a no-signalling behaviour on a measurement scenario: variables with finite
//!   outcome sets, a list of contexts (tuples of variables), and for each context a
//!   distribution over joint outcomes. Nonnegativity, normalisation per context and
//!   no-signalling (two contexts agree on the marginal over their common variables) are
//!   verified first; otherwise the table is refused.
//! - Packing: maximise sum_g q_g over deterministic global assignments g, subject to q >= 0
//!   and, for every cell, the sum of q_g over assignments consistent with the cell at most
//!   p(cell). CF := 1 - packing. Standard form (minimise c.x, A x = b, x >= 0):
//!   x = (q, slack), c = (-1, 0).
//! - Minimal negative mass: p = M (q_plus - q_minus) cell by cell with q_plus, q_minus >= 0;
//!   N_min := min sum q_minus. Standard form: x = (q_plus, q_minus), c = (0, 1), A = (M, -M).
//! - Certification. The kernel solver `wdp::obstruction::solve_standard_lp` returns a primal
//!   solution and no dual; the primal is checked by `verify_standard_lp`. The dual
//!   certificate is found by an exact basis solve, falling back to solving the dual LP with
//!   the same solver and cut generation over the columns of A, and is accepted only through
//!   `verify_dual`. Dual convention: y is dual feasible when A^T y <= c componentwise
//!   (y free), and its value is b.y. Weak duality gives c.x >= b.y for every feasible pair,
//!   so equal values certify both optima.
//! - Disjoint PR boxes: one PR box on contexts (0,2),(0,3),(1,2),(1,3) with signs
//!   (1,1,1,-1), cell value 1/2 when the outcome-equality sign matches. The legacy L1
//!   measure (distance in cells to the uniform mixture of the 8 assignments with CHSH
//!   score 2) is reproduced, and the exact L1 distance to the whole local set is computed
//!   by LP with a certified dual.
//!
//! Not checked: quantum realisability of any table. Exact rationals throughout.
//!
//! Five-setting case (1024 assignments, 100 cells). The default run re-verifies, against LPs
//! rebuilt from the formulas, the primal and dual certificates stored in
//! docs/cf_negative_mass_fixture.json; `--full` solves it from scratch and requires the
//! stored certificates to equal the fresh ones. In the default mode a regenerated fixture
//! carries the stored five-setting certificates over, so byte-identical regeneration says
//! nothing new about that entry: its soundness rests on `five_from_stored`.

use crate::pyjson::{py_repr, J};
use codex_check_common::sha256_hex;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use omega_codex_kernels::wdp::obstruction::{
    solve_standard_lp, verify_standard_lp, LinearProgramSolution, DEFAULT_MAX_PIVOTS,
};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub type Rat = BigRational;
pub const LABEL: &str = "FINITE_COMPUTATION";
pub const FIXTURE_REL: &str = "dag/derivations/08_finite_to_continuum/evidence/cf_negative_mass_fixture.json";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CfError {
    /// A table was refused (negative, not normalised, signalling, wrong cells).
    Table(String),
    /// An LP certificate failed an exact check.
    Certificate(String),
}

impl CfError {
    pub fn message(&self) -> &str {
        match self {
            CfError::Table(m) | CfError::Certificate(m) => m,
        }
    }
    /// The form `repr` gave the Python exception.
    pub fn repr(&self) -> String {
        match self {
            CfError::Table(m) => format!("TableError({})", py_repr(m)),
            CfError::Certificate(m) => format!("CertificateError({})", py_repr(m)),
        }
    }
}

fn cert_err<T>(msg: impl Into<String>) -> Result<T, CfError> {
    Err(CfError::Certificate(msg.into()))
}

pub fn fr(a: i64, b: i64) -> Rat {
    Rat::new(BigInt::from(a), BigInt::from(b))
}

pub fn fstr(x: &Rat) -> String {
    format!("{}/{}", x.numer(), x.denom())
}

// ---------------------------------------------------------------------------
// Scenarios and tables
// ---------------------------------------------------------------------------

/// All tuples with entry k below `sizes[k]`, the last entry varying fastest.
pub fn product(sizes: &[usize]) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for &s in sizes {
        out = out.into_iter().flat_map(|t| (0..s).map(move |x| [t.clone(), vec![x]].concat())).collect();
    }
    out
}

/// A cell: (context index, joint outcome).
pub type Cell = (usize, Vec<usize>);
pub type Table = BTreeMap<Cell, Rat>;

/// `variables[i]` is the number of outcomes of variable i; a context is a tuple of
/// variable indices.
#[derive(Clone, Debug)]
pub struct Scenario {
    pub variables: Vec<usize>,
    pub contexts: Vec<Vec<usize>>,
}

impl Scenario {
    pub fn outcomes(&self, ci: usize) -> Vec<Vec<usize>> {
        product(&self.contexts[ci].iter().map(|&v| self.variables[v]).collect::<Vec<_>>())
    }
    pub fn cells(&self) -> Vec<Cell> {
        (0..self.contexts.len()).flat_map(|ci| self.outcomes(ci).into_iter().map(move |o| (ci, o))).collect()
    }
    pub fn assignments(&self) -> Vec<Vec<usize>> {
        product(&self.variables)
    }
}

/// Binary-outcome Bell scenario; `settings[k]` is the number of settings of party k.
pub fn bell_scenario(settings: &[usize]) -> Scenario {
    let mut offsets = Vec::new();
    let mut n = 0;
    for &s in settings {
        offsets.push(n);
        n += s;
    }
    let contexts = product(settings).into_iter().map(|xs| xs.iter().zip(&offsets).map(|(x, off)| off + x).collect()).collect();
    Scenario { variables: vec![2; n], contexts }
}

fn cell_repr(cell: &Cell) -> String {
    let inner: Vec<String> = cell.1.iter().map(|o| o.to_string()).collect();
    let tuple = if inner.len() == 1 { format!("({},)", inner[0]) } else { format!("({})", inner.join(", ")) };
    format!("({}, {tuple})", cell.0)
}

/// Nonnegativity, normalisation per context, no-signalling. Returns the table, or the
/// reason it is refused.
pub fn check_table(sc: &Scenario, table: &Table) -> Result<Table, CfError> {
    let mut t = Table::new();
    for cell in sc.cells() {
        match table.get(&cell) {
            Some(v) => {
                t.insert(cell, v.clone());
            }
            None => return Err(CfError::Table(format!("missing cell {}", cell_repr(&cell)))),
        }
    }
    if table.len() != t.len() {
        return Err(CfError::Table("unexpected extra cells".into()));
    }
    for cell in sc.cells() {
        if t[&cell].is_negative() {
            return Err(CfError::Table(format!("negative probability at {}", cell_repr(&cell))));
        }
    }
    for ci in 0..sc.contexts.len() {
        let total = sc.outcomes(ci).into_iter().fold(Rat::zero(), |acc, o| acc + &t[&(ci, o)]);
        if !total.is_one() {
            return Err(CfError::Table(format!("context {ci} is not normalised")));
        }
    }
    for c1 in 0..sc.contexts.len() {
        for c2 in c1 + 1..sc.contexts.len() {
            let (v1, v2) = (&sc.contexts[c1], &sc.contexts[c2]);
            let common: Vec<usize> = v1.iter().copied().filter(|v| v2.contains(v)).collect();
            if common.is_empty() {
                continue;
            }
            let marginal = |c: usize, vars: &Vec<usize>| {
                let idx: Vec<usize> = common.iter().map(|v| vars.iter().position(|x| x == v).unwrap()).collect();
                let mut m: BTreeMap<Vec<usize>, Rat> = BTreeMap::new();
                for o in sc.outcomes(c) {
                    let key: Vec<usize> = idx.iter().map(|&i| o[i]).collect();
                    *m.entry(key).or_insert_with(Rat::zero) += &t[&(c, o)];
                }
                m
            };
            if marginal(c1, v1) != marginal(c2, v2) {
                return Err(CfError::Table(format!("signalling between contexts {c1} and {c2}")));
            }
        }
    }
    Ok(t)
}

/// 0-1 matrix: rows are cells, columns are deterministic assignments.
pub fn incidence(sc: &Scenario) -> (Vec<Cell>, Vec<Vec<usize>>, Vec<Vec<bool>>) {
    let (cells, assigns) = (sc.cells(), sc.assignments());
    let rows = cells
        .iter()
        .map(|(ci, o)| assigns.iter().map(|g| sc.contexts[*ci].iter().zip(o).all(|(&v, &oo)| g[v] == oo)).collect())
        .collect();
    (cells, assigns, rows)
}

// ---------------------------------------------------------------------------
// Tables
// ---------------------------------------------------------------------------

fn sign_of_parity(sum: usize) -> i64 {
    if sum % 2 == 0 {
        1
    } else {
        -1
    }
}

/// p_v(a,b|x,y) = (1 + v a b (-1)^(xy)) over 4, a = (-1)^o1, b = (-1)^o2.
pub fn isotropic_chsh(v: &Rat) -> (Scenario, Table) {
    let sc = bell_scenario(&[2, 2]);
    let mut t = Table::new();
    for (ci, (x, y)) in [(0usize, 2usize), (0, 3), (1, 2), (1, 3)].into_iter().enumerate() {
        let xy = if x * (y - 2) == 1 { -1 } else { 1 };
        for o in sc.outcomes(ci) {
            let ab = sign_of_parity(o[0] + o[1]);
            t.insert((ci, o), (Rat::one() + v * fr(ab * xy, 1)) / fr(4, 1));
        }
    }
    (sc, t)
}

pub fn mermin_chi(x: usize, y: usize, z: usize) -> i64 {
    match (x, y, z) {
        (0, 0, 0) => -1,
        (0, 1, 1) | (1, 0, 1) | (1, 1, 0) => 1,
        _ => 0,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MerminKind {
    /// The isotropic Mermin behaviour (1 + v chi (-1)^(a+b+c)) over 8.
    Q,
    /// (1/6) W + (1/3) l63 + (5/12) G + (1/12) Q_v: W uniform (1/4) on even-parity triples;
    /// l63 puts mass 1 on (1,1,1); G is uniform on odd-parity triples at setting (0,0,0)
    /// and on even-parity triples elsewhere.
    PStar,
}

/// Three parties, two settings, binary outcomes.
pub fn mermin_family(kind: MerminKind, v: &Rat) -> (Scenario, Table) {
    let sc = bell_scenario(&[2, 2, 2]);
    let mut t = Table::new();
    let quarter = fr(1, 4);
    for (ci, xyz) in product(&[2, 2, 2]).into_iter().enumerate() {
        let chi = mermin_chi(xyz[0], xyz[1], xyz[2]);
        for o in sc.outcomes(ci) {
            let par = (o[0] + o[1] + o[2]) % 2;
            let q = (Rat::one() + v * fr(chi * sign_of_parity(par), 1)) / fr(8, 1);
            if kind == MerminKind::Q {
                t.insert((ci, o), q);
                continue;
            }
            let w = if par == 0 { quarter.clone() } else { Rat::zero() };
            let l63 = if o == [1, 1, 1] { Rat::one() } else { Rat::zero() };
            let g_parity = if xyz == [0, 0, 0] { 1 } else { 0 };
            let g = if par == g_parity { quarter.clone() } else { Rat::zero() };
            t.insert((ci, o), fr(1, 6) * w + fr(1, 3) * l63 + fr(5, 12) * g + fr(1, 12) * q);
        }
    }
    (sc, t)
}

pub const FIVE_A: [(i64, i64); 5] = [(185, 0), (148, 111), (57, 176), (-57, 176), (-148, 111)];
pub const FIVE_B: [(i64, i64); 5] = [(175, 60), (111, 148), (0, 185), (-111, 148), (-175, 60)];

/// CW paper 003 Theorem 19: |Phi+>, five binary measurements per party, planar observable
/// zZ + xX with (z,x) = FIVE_A[i]/185 and FIVE_B[j]/185 (each of unit squared norm, checked
/// here); p(a,b|x,y) = (1 + a b A_x.B_y) over 4 for all 25 context pairs.
pub fn five_setting() -> Result<(Scenario, Table), CfError> {
    for (z, x) in FIVE_A.iter().chain(&FIVE_B) {
        if z * z + x * x != 185 * 185 {
            return Err(CfError::Table("direction is not of unit norm".into()));
        }
    }
    let sc = bell_scenario(&[5, 5]);
    let mut t = Table::new();
    for (ci, xy) in product(&[5, 5]).into_iter().enumerate() {
        let (a, b) = (FIVE_A[xy[0]], FIVE_B[xy[1]]);
        let dot = fr(a.0 * b.0 + a.1 * b.1, 185 * 185);
        for o in sc.outcomes(ci) {
            let ab = fr(sign_of_parity(o[0] + o[1]), 1);
            t.insert((ci, o), (Rat::one() + ab * &dot) / fr(4, 1));
        }
    }
    Ok((sc, t))
}

pub const PR_CONTEXTS: [(usize, usize); 4] = [(0, 2), (0, 3), (1, 2), (1, 3)];
pub const PR_SIGNS: [i64; 4] = [1, 1, 1, -1];

/// One or two disjoint PR boxes (4 variables and 4 contexts per box).
pub fn pr_boxes(copies: usize) -> (Scenario, Table) {
    let mut contexts = Vec::new();
    for k in 0..copies {
        contexts.extend(PR_CONTEXTS.iter().map(|(a, b)| vec![a + 4 * k, b + 4 * k]));
    }
    let sc = Scenario { variables: vec![2; 4 * copies], contexts };
    let mut t = Table::new();
    for ci in 0..sc.contexts.len() {
        for o in sc.outcomes(ci) {
            let equal_sign = if o[0] == o[1] { 1 } else { -1 };
            t.insert((ci, o), if equal_sign == PR_SIGNS[ci % 4] { fr(1, 2) } else { Rat::zero() });
        }
    }
    (sc, t)
}

// ---------------------------------------------------------------------------
// Exact LPs with primal and dual certificates
// ---------------------------------------------------------------------------

/// A linear program in standard form: minimise costs.x subject to matrix x = rhs, x >= 0.
#[derive(Clone, Debug)]
pub struct Lp {
    pub costs: Vec<Rat>,
    pub matrix: Vec<Vec<Rat>>,
    pub rhs: Vec<Rat>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cert {
    pub primal: Vec<Rat>,
    pub dual: Vec<Rat>,
    pub value: Rat,
    pub pivots: usize,
}

/// A^T y as a list of n rationals.
pub fn transposed_action(matrix: &[Vec<Rat>], y: &[Rat], n: usize) -> Vec<Rat> {
    let mut acc = vec![Rat::zero(); n];
    for (row, yi) in matrix.iter().zip(y) {
        if yi.is_zero() {
            continue;
        }
        for (j, a) in row.iter().enumerate() {
            if !a.is_zero() {
                acc[j] += a * yi;
            }
        }
    }
    acc
}

fn dot(a: &[Rat], b: &[Rat]) -> Rat {
    a.iter().zip(b).fold(Rat::zero(), |acc, (x, y)| acc + x * y)
}

/// Dual feasibility A^T y <= c componentwise (y free) and b.y == value.
pub fn verify_dual(lp: &Lp, y: &[Rat], value: &Rat) -> bool {
    let (m, n) = (lp.matrix.len(), lp.costs.len());
    if y.len() != m || lp.rhs.len() != m {
        return false;
    }
    let acc = transposed_action(&lp.matrix, y, n);
    if (0..n).any(|j| acc[j] > lp.costs[j]) {
        return false;
    }
    &dot(&lp.rhs, y) == value
}

pub fn verify_primal(lp: &Lp, primal: &[Rat], value: &Rat) -> bool {
    let sol = LinearProgramSolution { primal: primal.to_vec(), dual: Vec::new(), value: value.clone(), pivots: 0 };
    verify_standard_lp(&lp.costs, &lp.matrix, &lp.rhs, &sol)
}

/// Greedy exact selection of linearly independent columns, in the given order.
fn independent_columns(matrix: &[Vec<Rat>], order: &[usize]) -> Vec<usize> {
    let m = matrix.len();
    let mut pivots: Vec<(usize, Vec<Rat>)> = Vec::new();
    let mut chosen = Vec::new();
    for &j in order {
        let mut v: Vec<Rat> = (0..m).map(|i| matrix[i][j].clone()).collect();
        for (pr, w) in &pivots {
            if !v[*pr].is_zero() {
                let f = v[*pr].clone();
                for (x, y) in v.iter_mut().zip(w) {
                    *x -= &f * y;
                }
            }
        }
        let Some(pr) = (0..m).find(|&i| !v[i].is_zero()) else { continue };
        let f = v[pr].clone();
        pivots.push((pr, v.iter().map(|x| x / &f).collect()));
        chosen.push(j);
        if chosen.len() == m {
            break;
        }
    }
    chosen
}

/// Some y with sum_i matrix[i][j] y_i = costs[j] for j in cols (free variables 0).
fn solve_transposed(matrix: &[Vec<Rat>], costs: &[Rat], cols: &[usize], m: usize) -> Vec<Rat> {
    let r = cols.len();
    let mut rows: Vec<Vec<Rat>> = cols
        .iter()
        .map(|&j| (0..m).map(|i| matrix[i][j].clone()).chain(std::iter::once(costs[j].clone())).collect())
        .collect();
    let mut pivcols = Vec::new();
    let mut ri = 0;
    for c in 0..m {
        if ri == r {
            break;
        }
        let Some(pr) = (ri..r).find(|&k| !rows[k][c].is_zero()) else { continue };
        rows.swap(ri, pr);
        let f = rows[ri][c].clone();
        for x in rows[ri].iter_mut() {
            *x = &*x / &f;
        }
        let pivot_row = rows[ri].clone();
        for (k, row) in rows.iter_mut().enumerate() {
            if k != ri && !row[c].is_zero() {
                let g = row[c].clone();
                for (x, y) in row.iter_mut().zip(&pivot_row) {
                    *x -= &g * y;
                }
            }
        }
        pivcols.push(c);
        ri += 1;
    }
    let mut y = vec![Rat::zero(); m];
    for (k, &c) in pivcols.iter().enumerate() {
        y[c] = rows[k][m].clone();
    }
    y
}

/// Dual y with A^T y <= c and b.y = primal_value.
/// Stage 1: exact basis solve. A basis is completed from the support of the primal solution
/// (slack columns preferred) and y solves B^T y = c_B; this is dual feasible whenever that
/// basis is optimal. Stage 2 (fallback): the dual LP is solved with the kernel solver over a
/// growing set J of columns (cut generation), y = y_plus - y_minus. Either way the result is
/// accepted only if `verify_dual` holds, so the search itself is not trusted.
pub fn find_dual(lp: &Lp, primal_value: &Rat, support: &[usize]) -> Result<Vec<Rat>, CfError> {
    let (m, n) = (lp.matrix.len(), lp.costs.len());
    let pure_slack: Vec<usize> = (0..n)
        .filter(|&j| lp.costs[j].is_zero() && (0..m).filter(|&i| !lp.matrix[i][j].is_zero()).count() == 1)
        .collect();
    let seen: BTreeSet<usize> = support.iter().copied().collect();
    let slack_set: BTreeSet<usize> = pure_slack.iter().copied().collect();
    let rest: Vec<usize> = (0..n).filter(|j| !seen.contains(j)).collect();
    let order1: Vec<usize> = support
        .iter()
        .copied()
        .chain(pure_slack.iter().copied().filter(|j| !seen.contains(j)))
        .chain(rest.iter().copied().filter(|j| !slack_set.contains(j)))
        .collect();
    let order2: Vec<usize> = support.iter().copied().chain(rest.iter().copied()).collect();
    let mut first: Option<Vec<usize>> = None;
    for order in [order1, order2] {
        let cols = independent_columns(&lp.matrix, &order);
        if first.is_none() {
            first = Some(cols.clone());
        }
        let y = solve_transposed(&lp.matrix, &lp.costs, &cols, m);
        if verify_dual(lp, &y, primal_value) {
            return Ok(y);
        }
    }
    let mut cut: BTreeSet<usize> = first.unwrap_or_default().into_iter().collect();
    for _ in 0..80 {
        let cols: Vec<usize> = cut.iter().copied().collect();
        let k = cols.len();
        let cost: Vec<Rat> =
            lp.rhs.iter().map(|r| -r.clone()).chain(lp.rhs.iter().cloned()).chain((0..k).map(|_| Rat::zero())).collect();
        let mut a = Vec::with_capacity(k);
        let mut b = Vec::with_capacity(k);
        for (r, &j) in cols.iter().enumerate() {
            let mut row: Vec<Rat> = (0..m)
                .map(|i| lp.matrix[i][j].clone())
                .chain((0..m).map(|i| -lp.matrix[i][j].clone()))
                .chain((0..k).map(|_| Rat::zero()))
                .collect();
            row[2 * m + r] = Rat::one();
            a.push(row);
            b.push(lp.costs[j].clone());
        }
        let Ok(out) = solve_standard_lp(&cost, &a, &b, DEFAULT_MAX_PIVOTS) else {
            // unbounded restricted LP: add more columns
            cut.extend(0..n.min(k + 40));
            continue;
        };
        let y: Vec<Rat> = (0..m).map(|i| &out.primal[i] - &out.primal[m + i]).collect();
        let acc = transposed_action(&lp.matrix, &y, n);
        let mut viol: Vec<(Rat, usize)> =
            (0..n).filter(|j| acc[*j] > lp.costs[*j] && !cut.contains(j)).map(|j| (&acc[j] - &lp.costs[j], j)).collect();
        viol.sort_by(|x, y| y.cmp(x));
        if viol.is_empty() {
            if verify_dual(lp, &y, primal_value) {
                return Ok(y);
            }
            break;
        }
        cut.extend(viol.into_iter().take(40).map(|(_, j)| j));
    }
    cert_err("no dual certificate found")
}

/// Solve with the kernel solver; verify the primal with `verify_standard_lp` and the dual
/// with `verify_dual`.
pub fn solve_certified(lp: &Lp) -> Result<Cert, CfError> {
    let sol = match solve_standard_lp(&lp.costs, &lp.matrix, &lp.rhs, DEFAULT_MAX_PIVOTS) {
        Ok(sol) => sol,
        Err(refused) => return cert_err(format!("LP solver refused: {refused}")),
    };
    if !verify_standard_lp(&lp.costs, &lp.matrix, &lp.rhs, &sol) {
        return cert_err("primal verification failed");
    }
    let support: Vec<usize> = (0..sol.primal.len()).filter(|&j| !sol.primal[j].is_zero()).collect();
    let y = find_dual(lp, &sol.value, &support)?;
    if !verify_dual(lp, &y, &sol.value) {
        return cert_err("dual verification failed");
    }
    Ok(Cert { primal: sol.primal, dual: y, value: sol.value, pivots: sol.pivots })
}

/// SHA-256 of the certificate written as compact JSON with sorted keys (dual, primal,
/// value), each number as "numerator/denominator".
pub fn digest(cert: &Cert) -> String {
    let list = |v: &[Rat]| v.iter().map(|x| format!("\"{}\"", fstr(x))).collect::<Vec<_>>().join(",");
    let blob =
        format!("{{\"dual\":[{}],\"primal\":[{}],\"value\":\"{}\"}}", list(&cert.dual), list(&cert.primal), fstr(&cert.value));
    sha256_hex(blob.as_bytes())
}

fn unit(i: usize, n: usize, value: i64) -> impl Iterator<Item = Rat> {
    (0..n).map(move |k| if k == i { fr(value, 1) } else { Rat::zero() })
}

fn bits(row: &[bool], sign: i64) -> impl Iterator<Item = Rat> + '_ {
    row.iter().map(move |&b| if b { fr(sign, 1) } else { Rat::zero() })
}

fn consts(n: usize, value: i64) -> impl Iterator<Item = Rat> {
    (0..n).map(move |_| fr(value, 1))
}

pub fn packing_lp(sc: &Scenario, t: &Table) -> Lp {
    let (cells, assigns, a) = incidence(sc);
    let (g, c) = (assigns.len(), cells.len());
    Lp {
        costs: consts(g, -1).chain(consts(c, 0)).collect(),
        matrix: (0..c).map(|i| bits(&a[i], 1).chain(unit(i, c, 1)).collect()).collect(),
        rhs: cells.iter().map(|cell| t[cell].clone()).collect(),
    }
}

pub fn nmin_lp(sc: &Scenario, t: &Table) -> Lp {
    let (cells, assigns, a) = incidence(sc);
    let g = assigns.len();
    Lp {
        costs: consts(g, 0).chain(consts(g, 1)).collect(),
        matrix: a.iter().map(|row| bits(row, 1).chain(bits(row, -1)).collect()).collect(),
        rhs: cells.iter().map(|cell| t[cell].clone()).collect(),
    }
}

/// min sum |p - M q| over local q (q >= 0, sum q = 1): variables q, u, v with
/// M q + u - v = p, sum q = 1, cost sum(u + v).
pub fn l1_lp(sc: &Scenario, t: &Table) -> Lp {
    let (cells, assigns, a) = incidence(sc);
    let (g, c) = (assigns.len(), cells.len());
    let mut matrix: Vec<Vec<Rat>> =
        (0..c).map(|i| bits(&a[i], 1).chain(unit(i, c, 1)).chain(unit(i, c, -1)).collect()).collect();
    matrix.push(consts(g, 1).chain(consts(2 * c, 0)).collect());
    Lp {
        costs: consts(g, 0).chain(consts(2 * c, 1)).collect(),
        matrix,
        rhs: cells.iter().map(|cell| t[cell].clone()).chain(std::iter::once(Rat::one())).collect(),
    }
}

/// Packing LP with certificates verified on the full LP. As a search aid only, assignments
/// that use a cell of probability 0 (their weight is forced to 0) are left out of the first
/// solve; the primal is padded with zeros and the dual has y_i lowered to at most -1 on zero
/// cells (b_i = 0, so the value is unchanged and every omitted column is satisfied because
/// y <= 0 elsewhere). Both certificates are then verified against the unreduced LP.
pub fn packing_certified(sc: &Scenario, t: &Table) -> Result<Cert, CfError> {
    let lp = packing_lp(sc, t);
    let (cells, assigns, a) = incidence(sc);
    let (g, c) = (assigns.len(), cells.len());
    let zero_rows: Vec<usize> = (0..c).filter(|&i| lp.rhs[i].is_zero()).collect();
    let keep: Vec<usize> = (0..g).filter(|&col| !zero_rows.iter().any(|&i| a[i][col])).collect();
    let reduced = Lp {
        costs: consts(keep.len(), -1).chain(consts(c, 0)).collect(),
        matrix: (0..c)
            .map(|i| keep.iter().map(|&col| if a[i][col] { Rat::one() } else { Rat::zero() }).chain(unit(i, c, 1)).collect())
            .collect(),
        rhs: lp.rhs.clone(),
    };
    let cert = solve_certified(&reduced)?;
    let mut primal = vec![Rat::zero(); g + c];
    for (pos, &col) in keep.iter().enumerate() {
        primal[col] = cert.primal[pos].clone();
    }
    for k in 0..c {
        primal[g + k] = cert.primal[keep.len() + k].clone();
    }
    let mut y = cert.dual.clone();
    for &i in &zero_rows {
        if y[i] > fr(-1, 1) {
            y[i] = fr(-1, 1);
        }
    }
    if !verify_primal(&lp, &primal, &cert.value) {
        return cert_err("lifted primal verification failed");
    }
    if !verify_dual(&lp, &y, &cert.value) {
        return cert_err("lifted dual verification failed");
    }
    Ok(Cert { primal, dual: y, value: cert.value, pivots: cert.pivots })
}

#[derive(Clone, Debug)]
pub struct CaseResult {
    pub name: String,
    pub contexts: usize,
    pub cells: usize,
    pub assignments: usize,
    pub packing: Rat,
    pub cf: Rat,
    pub n_min: Rat,
    pub cf_le_m_minus_1_times_nmin: bool,
    pub packing_digest: String,
    pub nmin_digest: String,
    pub ms: u128,
    pub packing_cert: Cert,
    pub nmin_cert: Cert,
}

fn summarise(name: &str, sc: &Scenario, t: &Table, p_cert: Cert, n_cert: Cert, ms: u128) -> CaseResult {
    let packing = -p_cert.value.clone();
    let cf = Rat::one() - &packing;
    let n_min = n_cert.value.clone();
    let m = sc.contexts.len();
    CaseResult {
        name: name.to_string(),
        contexts: m,
        cells: t.len(),
        assignments: sc.assignments().len(),
        cf_le_m_minus_1_times_nmin: cf <= fr(m as i64 - 1, 1) * &n_min,
        packing,
        cf,
        n_min,
        packing_digest: digest(&p_cert),
        nmin_digest: digest(&n_cert),
        ms,
        packing_cert: p_cert,
        nmin_cert: n_cert,
    }
}

pub fn analyse(name: &str, sc: &Scenario, t: &Table) -> Result<CaseResult, CfError> {
    let t = check_table(sc, t)?;
    let t0 = Instant::now();
    let p_cert = packing_certified(sc, &t)?;
    let n_cert = solve_certified(&nmin_lp(sc, &t))?;
    Ok(summarise(name, sc, &t, p_cert, n_cert, t0.elapsed().as_millis()))
}

fn sparse(vec: &[Rat]) -> J {
    J::Obj(vec.iter().enumerate().filter(|(_, x)| !x.is_zero()).map(|(i, x)| (i.to_string(), J::Str(fstr(x)))).collect())
}

/// An integer as Python's `int(str)` reads it: surrounding blanks, an optional sign, digits.
fn parse_int(s: &str) -> Option<BigInt> {
    let t = s.trim();
    let digits = t.strip_prefix(['+', '-']).unwrap_or(t);
    if digits.is_empty() || !digits.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    t.strip_prefix('+').unwrap_or(t).parse().ok()
}

/// Read "numerator/denominator" with a positive denominator; anything else is refused.
pub fn parse_stored_fraction(s: &J) -> Result<Rat, CfError> {
    let Some(text) = s.as_str() else {
        return cert_err(format!("stored certificate entry is not a string: {}", s.repr()));
    };
    let malformed = || CfError::Certificate(format!("stored certificate entry malformed: {}", py_repr(text)));
    let parts: Vec<&str> = text.split('/').collect();
    if parts.len() != 2 {
        return Err(malformed());
    }
    let (a, b) = (parse_int(parts[0]).ok_or_else(malformed)?, parse_int(parts[1]).ok_or_else(malformed)?);
    if !b.is_positive() {
        return Err(malformed());
    }
    Ok(Rat::new(a, b))
}

fn dense(sp: &[(String, J)], n: usize) -> Result<Vec<Rat>, CfError> {
    let mut v = vec![Rat::zero(); n];
    for (k, s) in sp {
        let Some(i) = parse_int(k) else {
            return cert_err(format!("stored certificate index malformed: {}", py_repr(k)));
        };
        match usize::try_from(i) {
            Ok(i) if i < n => v[i] = parse_stored_fraction(s)?,
            _ => return cert_err(format!("stored certificate index out of range: {}", py_repr(k))),
        }
    }
    Ok(v)
}

/// Verify the stored certificates of the five-setting case against LPs rebuilt from the
/// formulas (no solving): primal by `verify_standard_lp`, dual by `verify_dual`; the values
/// are then read off the verified certificates.
pub fn five_from_stored(stored: &J) -> Result<CaseResult, CfError> {
    let (sc, t) = five_setting()?;
    let t = check_table(&sc, &t)?;
    let t0 = Instant::now();
    let mut certs = Vec::new();
    for (key, lp) in [("packing", packing_lp(&sc, &t)), ("nmin", nmin_lp(&sc, &t))] {
        let block = stored.g(key);
        let (Some(primal_nonzero), Some(dual)) = (block.g("primal_nonzero").as_obj(), block.g("dual").as_arr()) else {
            return cert_err(format!("stored certificate block malformed: {key}"));
        };
        let primal = dense(primal_nonzero, lp.costs.len())?;
        let y = dual.iter().map(parse_stored_fraction).collect::<Result<Vec<Rat>, CfError>>()?;
        let value = dot(&lp.costs, &primal);
        if !verify_primal(&lp, &primal, &value) {
            return cert_err(format!("stored primal certificate fails: {key}"));
        }
        if !verify_dual(&lp, &y, &value) {
            return cert_err(format!("stored dual certificate fails: {key}"));
        }
        certs.push(Cert { primal, dual: y, value, pivots: 0 });
    }
    let n_cert = certs.pop().unwrap();
    let p_cert = certs.pop().unwrap();
    Ok(summarise("five_setting", &sc, &t, p_cert, n_cert, t0.elapsed().as_millis()))
}

pub fn stored_cert_block(r: &CaseResult) -> J {
    let block = |c: &Cert| {
        J::obj(vec![("primal_nonzero", sparse(&c.primal)), ("dual", J::Arr(c.dual.iter().map(|x| J::Str(fstr(x))).collect()))])
    };
    J::obj(vec![("packing", block(&r.packing_cert)), ("nmin", block(&r.nmin_cert))])
}

pub fn default_fixture() -> PathBuf {
    codex_check_common::repo_path(FIXTURE_REL)
}

/// Stored five-setting certificates: from `path` when that file exists, otherwise from the
/// committed fixture. `None` when no certificate block can be read.
pub fn load_stored_five(path: Option<&Path>) -> Option<J> {
    let source = match path {
        Some(p) if p.exists() => p.to_path_buf(),
        _ => default_fixture(),
    };
    let data = J::parse(&std::fs::read_to_string(source).ok()?).ok()?;
    data.get("cases")?.get("five_setting")?.get("certificates").cloned()
}

// ---------------------------------------------------------------------------
// Cases
// ---------------------------------------------------------------------------

pub fn visibilities() -> Vec<Rat> {
    vec![fr(0, 1), fr(1, 4), fr(1, 2), fr(5, 8), fr(3, 4), fr(1, 1)]
}

pub fn chsh_name(v: &Rat) -> String {
    if v.is_integer() {
        format!("chsh_v={}", v.numer())
    } else {
        format!("chsh_v={}", fstr(v))
    }
}

/// name -> (packing, CF, N_min); `None` where N_min is not pinned.
pub const PINNED: [(&str, &str, &str, Option<&str>); 10] = [
    ("chsh_v=0", "1", "0", Some("0")),
    ("chsh_v=1/4", "1", "0", Some("0")),
    ("chsh_v=1/2", "1", "0", Some("0")),
    ("chsh_v=5/8", "3/4", "1/4", Some("1/8")),
    ("chsh_v=3/4", "1/2", "1/2", Some("1/4")),
    ("chsh_v=1", "0", "1", Some("1/2")),
    ("mermin_pstar", "45/64", "19/64", Some("25/256")),
    ("five_setting", "227/925", "698/925", Some("167/925")),
    ("pr_box", "0", "1", None),
    ("pr_pair", "0", "1", None),
];

fn norm(s: &str) -> String {
    if s.contains('/') {
        s.to_string()
    } else {
        format!("{s}/1")
    }
}

pub type Cases = BTreeMap<String, CaseResult>;

pub fn run_cases(full: bool, stored: Option<&J>) -> Result<Cases, CfError> {
    let mut res = Cases::new();
    let mut put = |name: &str, (sc, t): (Scenario, Table)| -> Result<(), CfError> {
        res.insert(name.to_string(), analyse(name, &sc, &t)?);
        Ok(())
    };
    for v in visibilities() {
        put(&chsh_name(&v), isotropic_chsh(&v))?;
    }
    put("mermin_pstar", mermin_family(MerminKind::PStar, &fr(5, 8)))?;
    put("mermin_Q_5/8", mermin_family(MerminKind::Q, &fr(5, 8)))?;
    put("pr_box", pr_boxes(1))?;
    put("pr_pair", pr_boxes(2))?;
    if full {
        put("five_setting", five_setting()?)?;
    } else if let Some(stored) = stored {
        res.insert("five_setting".into(), five_from_stored(stored)?);
    }
    Ok(res)
}

/// Reproduce `contextual_fraction_is_not_general_l1_half`: L1 distance (sum over cells) of
/// the PR table to the uniform mixture of the 8 assignments with CHSH score 2 (per box;
/// product mixture on the pair), computed cell by cell.
pub fn legacy_l1_measure(copies: usize) -> Result<Rat, CfError> {
    let assignments = product(&[2, 2, 2, 2]);
    let score = |g: &Vec<usize>| -> i64 {
        PR_CONTEXTS.iter().zip(PR_SIGNS).map(|(&(a, b), s)| s * if g[a] == g[b] { 1 } else { -1 }).sum()
    };
    let support: Vec<&Vec<usize>> = assignments.iter().filter(|g| score(g) == 2).collect();
    if support.len() != 8 || assignments.iter().any(|g| score(g) > 2) {
        return cert_err("CHSH score 2 support is not 8 assignments");
    }
    let (sc, t) = pr_boxes(copies);
    let mut total = Rat::zero();
    for (ci, o) in sc.cells() {
        let (a, b) = PR_CONTEXTS[ci % 4];
        let local = fr(support.iter().filter(|g| g[a] == o[0] && g[b] == o[1]).count() as i64, 8);
        total += (&t[&(ci, o)] - local).abs();
    }
    for bx in 0..copies {
        for g in &assignments {
            if PR_CONTEXTS.iter().enumerate().all(|(c, &(a, b))| t[&(4 * bx + c, vec![g[a], g[b]])].is_positive()) {
                return cert_err("an assignment lies in the support of a PR box");
            }
        }
    }
    Ok(total)
}

#[derive(Clone, Debug)]
pub struct L1Case {
    pub legacy_measure: Rat,
    pub exact_l1_distance: Rat,
    pub digest: String,
}

pub fn l1_cases() -> Result<BTreeMap<String, L1Case>, CfError> {
    let mut out = BTreeMap::new();
    for (copies, name) in [(1, "pr_box"), (2, "pr_pair")] {
        let (sc, t) = pr_boxes(copies);
        let t = check_table(&sc, &t)?;
        let cert = solve_certified(&l1_lp(&sc, &t))?;
        out.insert(
            name.to_string(),
            L1Case { legacy_measure: legacy_l1_measure(copies)?, digest: digest(&cert), exact_l1_distance: cert.value },
        );
    }
    Ok(out)
}

fn refused(sc: &Scenario, table: &Table, fragment: &str) -> bool {
    matches!(check_table(sc, table), Err(CfError::Table(m)) if m.contains(fragment))
}

/// Forge a dual with the same value b.y as the feasible dual y that violates A^T y <= c in
/// at least one column: y is moved along a direction d with b.d = 0 until some column is
/// violated. Returns (forged vector, violated column).
pub fn same_value_infeasible_dual(lp: &Lp, y: &[Rat]) -> Result<(Vec<Rat>, usize), CfError> {
    let (m, n) = (lp.matrix.len(), lp.costs.len());
    let zero_rows: Vec<usize> = (0..m).filter(|&i| lp.rhs[i].is_zero()).collect();
    let other_rows: Vec<usize> = (0..m).filter(|&i| !lp.rhs[i].is_zero()).collect();
    let mut directions: Vec<Vec<(usize, Rat)>> = zero_rows.iter().map(|&i| vec![(i, Rat::one())]).collect();
    directions.extend(other_rows.windows(2).map(|w| vec![(w[0], lp.rhs[w[1]].clone()), (w[1], -lp.rhs[w[0]].clone())]));
    let base = transposed_action(&lp.matrix, y, n);
    if (0..n).any(|j| base[j] > lp.costs[j]) {
        return cert_err("the forgery helper needs a feasible dual as input");
    }
    for d in directions {
        let mut dvec = vec![Rat::zero(); m];
        for (i, x) in d {
            dvec[i] = x;
        }
        if !dot(&lp.rhs, &dvec).is_zero() {
            return cert_err("forgery direction changes the dual value");
        }
        let g = transposed_action(&lp.matrix, &dvec, n);
        for j in 0..n {
            if g[j].is_zero() {
                continue;
            }
            let slack = &lp.costs[j] - &base[j];
            let mut step = (slack + Rat::one()) / g[j].abs();
            if g[j].is_negative() {
                step = -step;
            }
            let forged: Vec<Rat> = (0..m).map(|i| &y[i] + &step * &dvec[i]).collect();
            if forged != y {
                return Ok((forged, j));
            }
        }
    }
    cert_err("no value-preserving infeasible direction found")
}

/// `verify_dual` on a 2 x 3 system with b = 0 (so every dual has value 0): one feasible dual
/// is accepted, and three duals that each violate exactly one of the three columns are
/// rejected. A check that skips any one column fails here.
pub fn column_isolation_controls() -> Vec<(String, bool)> {
    let one = Rat::one;
    let zero = Rat::zero;
    let lp = Lp {
        costs: vec![one(), one(), one()],
        matrix: vec![vec![one(), zero(), one()], vec![zero(), one(), one()]],
        rhs: vec![zero(), zero()],
    };
    let mut out = vec![("isolation system: feasible dual accepted".to_string(), verify_dual(&lp, &[one(), zero()], &zero()))];
    for (col, y) in [(0, [fr(2, 1), fr(-1, 1)]), (1, [fr(-1, 1), fr(2, 1)]), (2, [one(), one()])] {
        let action = transposed_action(&lp.matrix, &y, 3);
        let violated: Vec<usize> = (0..3).filter(|&j| action[j] > lp.costs[j]).collect();
        out.push((
            format!("isolation system: dual violating only column {col} rejected"),
            violated == [col] && !verify_dual(&lp, &y, &zero()),
        ));
    }
    out
}

/// Each entry: (name, behaved as expected). All must be true.
pub fn negative_controls() -> Result<Vec<(String, bool)>, CfError> {
    let mut results = Vec::new();
    let (sc, t) = isotropic_chsh(&fr(5, 8));
    let t = check_table(&sc, &t)?;
    let cert = packing_certified(&sc, &t)?;
    let lp = packing_lp(&sc, &t);
    results.push(("genuine dual certificate accepted".to_string(), verify_dual(&lp, &cert.dual, &cert.value)));
    let mut forged = cert.dual.clone();
    let k = forged.iter().position(|x| !x.is_zero()).ok_or_else(|| CfError::Certificate("zero dual".into()))?;
    forged[k] += fr(1, 7);
    results.push(("forged dual (one entry changed) rejected".to_string(), !verify_dual(&lp, &forged, &cert.value)));
    results.push((
        "dual with wrong value rejected".to_string(),
        !verify_dual(&lp, &cert.dual, &(&cert.value + Rat::one())),
    ));
    // The two controls above are rejected by the value test b.y == value. The next ones keep
    // the value and break only feasibility, so they are rejected by A^T y <= c alone.
    let n_lp = nmin_lp(&sc, &t);
    let n_cert = solve_certified(&n_lp)?;
    for (lp_name, some_lp, some_cert) in [("packing", &lp, &cert), ("negative-mass", &n_lp, &n_cert)] {
        let (shifted, col) = same_value_infeasible_dual(some_lp, &some_cert.dual)?;
        let same_value = dot(&some_lp.rhs, &shifted) == some_cert.value;
        let violated = transposed_action(&some_lp.matrix, &shifted, some_lp.costs.len())[col] > some_lp.costs[col];
        results.push((
            format!("{lp_name} dual with the right value but infeasible in one column rejected"),
            same_value && violated && !verify_dual(some_lp, &shifted, &some_cert.value),
        ));
    }
    results.extend(column_isolation_controls());
    let mut forged_p = cert.primal.clone();
    forged_p[0] += fr(1, 5);
    results.push(("forged primal rejected".to_string(), !verify_primal(&lp, &forged_p, &cert.value)));
    let (c00, c11): (Cell, Cell) = ((0, vec![0, 0]), (0, vec![1, 1]));
    let mut bad = t.clone();
    *bad.get_mut(&c00).unwrap() += fr(1, 16);
    *bad.get_mut(&c11).unwrap() -= fr(1, 16);
    results.push(("signalling table (one marginal perturbed) refused".to_string(), refused(&sc, &bad, "signalling")));
    let mut bad = t.clone();
    *bad.get_mut(&c00).unwrap() += fr(1, 100);
    results.push(("non-normalised table refused".to_string(), refused(&sc, &bad, "normalised")));
    let mut bad = t.clone();
    let delta = &bad[&c00] + fr(1, 8);
    bad.insert(c00, fr(-1, 8));
    *bad.get_mut(&c11).unwrap() += delta;
    results.push(("negative entry refused".to_string(), refused(&sc, &bad, "negative")));
    Ok(results)
}

// ---------------------------------------------------------------------------
// Fixture, comparison, report
// ---------------------------------------------------------------------------

pub fn build_fixture(res: &Cases, l1: &BTreeMap<String, L1Case>) -> J {
    let n = |x: usize| J::int(x as i64);
    let mut cases = Vec::new();
    for (k, r) in res {
        let mut case = J::obj(vec![
            ("packing", J::Str(fstr(&r.packing))),
            ("CF", J::Str(fstr(&r.cf))),
            ("N_min", J::Str(fstr(&r.n_min))),
            ("contexts", n(r.contexts)),
            ("cells", n(r.cells)),
            ("assignments", n(r.assignments)),
            ("sha256", J::obj(vec![("packing_cert", J::s(&r.packing_digest)), ("nmin_cert", J::s(&r.nmin_digest))])),
        ]);
        if k == "five_setting" {
            case.set("certificates", stored_cert_block(r));
        }
        cases.push((k.clone(), case));
    }
    let l1_entries = l1
        .iter()
        .map(|(k, v)| {
            let entry = J::obj(vec![
                ("legacy_measure", J::Str(fstr(&v.legacy_measure))),
                ("exact_l1_distance", J::Str(fstr(&v.exact_l1_distance))),
                ("sha256", J::s(&v.digest)),
            ]);
            (k.clone(), entry)
        })
        .collect();
    J::obj(vec![
        ("label", J::s(LABEL)),
        ("note", J::s("exact simplex over Fractions; quantum realisability not checked")),
        ("cases", J::Obj(cases)),
        ("l1", J::Obj(l1_entries)),
    ])
}

/// Sorted keys, indent 2, final newline.
pub fn canonical(obj: &J) -> String {
    format!("{}\n", obj.sorted_keys().dumps_indent2(true))
}

pub fn collect_failures(res: &Cases, l1: &BTreeMap<String, L1Case>, controls: &[(String, bool)]) -> Vec<String> {
    let mut failures = Vec::new();
    for (name, pk, cf, nm) in PINNED {
        let Some(r) = res.get(name) else {
            failures.push(format!("{name}: not computed (stored certificate missing)"));
            continue;
        };
        if fstr(&r.packing) != norm(pk) {
            failures.push(format!("{name}: packing {} != {pk}", fstr(&r.packing)));
        }
        if fstr(&r.cf) != norm(cf) {
            failures.push(format!("{name}: CF {} != {cf}", fstr(&r.cf)));
        }
        if let Some(nm) = nm {
            if fstr(&r.n_min) != norm(nm) {
                failures.push(format!("{name}: N_min {} != {nm}", fstr(&r.n_min)));
            }
        }
    }
    let two = fr(2, 1);
    for v in visibilities() {
        let r = &res[&chsh_name(&v)];
        let cf = (&two * &v - Rat::one()).max(Rat::zero());
        let nm = (&v - fr(1, 2)).max(Rat::zero());
        if r.cf != cf || r.n_min != nm {
            failures.push(format!("{}: family formula CF = max(0, 2v-1), N_min = max(0, v-1/2) differs", chsh_name(&v)));
        }
    }
    for (k, r) in res {
        if !r.cf_le_m_minus_1_times_nmin {
            failures.push(format!("{k}: CF <= (m-1) N_min fails"));
        }
    }
    let (ps, q) = (&res["mermin_pstar"], &res["chsh_v=5/8"]);
    if ps.cf <= &two * &ps.n_min {
        failures.push("pstar: CF > 2 N_min fails".into());
    }
    if !(q.cf < ps.cf && q.n_min > ps.n_min) {
        failures.push("order reversal pstar vs Q_{5/8} fails".into());
    }
    if let Some(f) = res.get("five_setting") {
        if f.cf <= fr(4, 1) * &f.n_min {
            failures.push("five_setting: CF > 4 N_min fails".into());
        }
    }
    for (name, d) in [("pr_box", 2), ("pr_pair", 4)] {
        if l1[name].legacy_measure != fr(d, 1) || l1[name].exact_l1_distance != fr(d, 1) {
            failures.push(format!("{name}: L1 distance is not {d}"));
        }
    }
    for (name, ok) in controls {
        if !ok {
            failures.push(format!("negative control failed: {name}"));
        }
    }
    failures
}

fn fmt_ms(ms: u128) -> String {
    format!("{}.{:03}", ms / 1000, ms % 1000)
}

fn py_bool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

#[derive(Clone, Debug, Default)]
pub struct Args {
    pub write_fixture: bool,
    pub full: bool,
    pub fixture: Option<PathBuf>,
}

pub const USAGE: &str = "usage: check_cf_negative_mass [-h] [--write-fixture] [--full] [--fixture FIXTURE]";

pub fn parse_args(argv: &[String]) -> Result<Args, String> {
    let mut args = Args::default();
    let mut it = argv.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--write-fixture" => args.write_fixture = true,
            "--full" => args.full = true,
            "--fixture" => {
                args.fixture = Some(PathBuf::from(it.next().ok_or("argument --fixture: expected one argument")?))
            }
            other => match other.strip_prefix("--fixture=") {
                Some(p) => args.fixture = Some(PathBuf::from(p)),
                None => return Err(format!("unrecognized arguments: {other}")),
            },
        }
    }
    Ok(args)
}

/// The whole check. Writes the report to `out`; returns the exit status (0 exactly when
/// every pinned value, certificate, negative control and the stored fixture agree).
pub fn run(args: &Args, out: &mut dyn Write) -> std::io::Result<i32> {
    let t0 = Instant::now();
    let path = args.fixture.clone().unwrap_or_else(default_fixture);
    // Prevent path traversal attacks by rejecting paths containing '..'.
    if path.components().any(|c| c == std::path::Component::ParentDir) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Invalid input: {}", path.display()),
        ));
    }
    let stored = load_stored_five(Some(&path));
    let mut failures = Vec::new();
    let computed = (|| -> Result<_, CfError> {
        let res = run_cases(args.full, stored.as_ref())?;
        Ok((res, l1_cases()?, negative_controls()?))
    })();
    let (res, l1, controls) = match computed {
        Ok(x) => x,
        Err(e) => {
            writeln!(out, "FAIL: {}", e.repr())?;
            return Ok(1);
        }
    };
    if let (true, Some(stored)) = (args.full, &stored) {
        if stored_cert_block(&res["five_setting"]).sorted_keys() != stored.sorted_keys() {
            failures.push("freshly solved five-setting certificates differ from the stored ones".to_string());
        }
    }
    failures.extend(collect_failures(&res, &l1, &controls));
    writeln!(out, "{LABEL}: exact CF and N_min by simplex over Fractions; quantum realisability NOT checked")?;
    writeln!(
        out,
        "{:<14}{:>3}{:>6}{:>7}{:>11}{:>10}{:>10}  CF>2N CF>4N  seconds",
        "case", "m", "cells", "assign", "packing", "CF", "N_min"
    )?;
    for (k, r) in &res {
        writeln!(
            out,
            "{:<14}{:>3}{:>6}{:>7}{:>11}{:>10}{:>10}  {:<5} {:<5}  {}{}",
            k,
            r.contexts,
            r.cells,
            r.assignments,
            fstr(&r.packing),
            fstr(&r.cf),
            fstr(&r.n_min),
            py_bool(r.cf > fr(2, 1) * &r.n_min),
            py_bool(r.cf > fr(4, 1) * &r.n_min),
            fmt_ms(r.ms),
            if k == "five_setting" && !args.full { "  (stored certificates re-verified)" } else { "" }
        )?;
    }
    for (k, v) in &l1 {
        writeln!(
            out,
            "{LABEL}: {k}: CHSH-L1 distance, legacy measure {}, exact LP minimum {}; CF {}",
            fstr(&v.legacy_measure),
            fstr(&v.exact_l1_distance),
            fstr(&res[k].cf)
        )?;
    }
    writeln!(out, "{LABEL}: CF is not half of the L1 defect in general (pair: L1 4, CF 1)")?;
    let (ps, q) = (&res["mermin_pstar"], &res["chsh_v=5/8"]);
    writeln!(
        out,
        "{LABEL}: order reversal: p* CF {} > 2 N_min {}; Q_5/8 has smaller CF {} and larger N_min {}",
        fstr(&ps.cf),
        fstr(&(fr(2, 1) * &ps.n_min)),
        fstr(&q.cf),
        fstr(&q.n_min)
    )?;
    writeln!(
        out,
        "{LABEL}: negative controls rejected as expected: {} of {}",
        controls.iter().filter(|(_, ok)| *ok).count(),
        controls.len()
    )?;
    if res.contains_key("five_setting") {
        let text = canonical(&build_fixture(&res, &l1));
        if args.write_fixture {
            if !failures.is_empty() {
                writeln!(out, "refusing to write fixture: {}", failures.join("; "))?;
                return Ok(1);
            }
            std::fs::write(&path, &text)?;
            writeln!(out, "wrote {}", path.display())?;
        } else if path.exists() {
            if std::fs::read_to_string(&path)?.replace("\r\n", "\n") != text {
                failures.push("fixture differs from fresh computation".into());
            }
        } else {
            failures.push("fixture missing (run with --write-fixture)".into());
        }
    } else {
        failures.push("five-setting stored certificates missing: run --write-fixture --full once".into());
    }
    writeln!(out, "total seconds {}", fmt_ms(t0.elapsed().as_millis()))?;
    if !failures.is_empty() {
        writeln!(out, "FAIL: {}", failures.join("; "))?;
        return Ok(1);
    }
    writeln!(out, "PASS")?;
    Ok(0)
}
