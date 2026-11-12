//! Cluster merging, a trapezoid-rule error tally, small exact matrix tools
//! (commutators, Kronecker products, qubit partial traces, two-site
//! embeddings) and a short-time trace-defect check on supplied model data.
//!
//! Ported from `code/python/src/po/caqd.py` (omega_codex, 2026-11-12).
//! Reconstructed; no legacy Rust file matched. Arithmetic is `BigRational`.
//!
//! Scope of [`certify_hamiltonian_short_time_defect`]: every "norm" below is
//! the entrywise l1 sum `sum |a_rc|` of a matrix (the Python called these
//! operator-norm bounds; they are not operator norms). The second-derivative,
//! cross-velocity and remainder matrices are data carried by the model, not
//! derived from a Hamiltonian; the function checks inequalities between their
//! entrywise sums and `g`. The builders below supply those matrices as
//! literals (only `v1` is computed, as a commutator).
//!
//! AuthorityEffect: None.

use num_bigint::BigUint;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

use super::core_types::{q, Outcome, RationalMatrix, RefusalCode, Refused};

pub const REMAINDER_FACTOR_1: i64 = 24;
pub const FIRST_ORDER_COMMUTATOR_FACTOR_1: i64 = 2;
pub const SECOND_ORDER_COMMUTATOR_FACTOR_1: i64 = 8;
pub const SECOND_ORDER_COMMUTATOR_FACTOR_2: i64 = 24;

/// Sorted distinct site ids with a dimension `>= 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantumCluster {
    sites: Vec<i64>,
    dim: BigUint,
}

impl QuantumCluster {
    pub fn new(sites: Vec<i64>, dim: BigUint) -> Outcome<Self> {
        if sites.windows(2).any(|w| w[0] >= w[1]) {
            return Err(Refused::invalid(format!(
                "Cluster sites {sites:?} must be strictly sorted and unique"
            )));
        }
        if dim.is_zero() {
            return Err(Refused::invalid("Cluster dimension must be >= 1"));
        }
        Ok(Self { sites, dim })
    }

    pub fn sites(&self) -> &[i64] {
        &self.sites
    }

    pub fn dim(&self) -> &BigUint {
        &self.dim
    }
}

/// Entrywise l1 sum `sum_rc |a_rc|`.
pub fn matrix_entrywise_l1(m: &RationalMatrix) -> BigRational {
    super::core_types::abs_sum(&m.data.concat())
}

/// `[H, X] = HX - XH`.
pub fn matrix_commutator(h: &RationalMatrix, x: &RationalMatrix) -> Outcome<RationalMatrix> {
    h.matmul(x)?.sub(&x.matmul(h)?)
}

/// `[H, [H, X]]`.
pub fn matrix_double_commutator(h: &RationalMatrix, x: &RationalMatrix) -> Outcome<RationalMatrix> {
    matrix_commutator(h, &matrix_commutator(h, x)?)
}

pub fn matrix_trace(m: &RationalMatrix) -> Outcome<BigRational> {
    if m.rows != m.cols {
        return Err(Refused::invalid("Trace requires a square matrix"));
    }
    Ok((0..m.rows).map(|i| m.data[i][i].clone()).sum())
}

/// Kronecker product `A ⊗ B`.
pub fn matrix_kron(a: &RationalMatrix, b: &RationalMatrix) -> RationalMatrix {
    let mut out = RationalMatrix::zeros(a.rows * b.rows, a.cols * b.cols);
    for ra in 0..a.rows {
        for rb in 0..b.rows {
            for ca in 0..a.cols {
                for cb in 0..b.cols {
                    out.data[ra * b.rows + rb][ca * b.cols + cb] = &a.data[ra][ca] * &b.data[rb][cb];
                }
            }
        }
    }
    out
}

/// Left-to-right Kronecker product of a non-empty list.
pub fn matrix_kron_n(factors: &[RationalMatrix]) -> Outcome<RationalMatrix> {
    let (first, rest) = factors
        .split_first()
        .ok_or_else(|| Refused::invalid("matrix_kron_n requires at least one matrix factor"))?;
    Ok(rest.iter().fold(first.clone(), |acc, m| matrix_kron(&acc, m)))
}

fn require_4x4(m: &RationalMatrix, what: &str) -> Outcome<()> {
    if m.rows != 4 || m.cols != 4 {
        return Err(Refused::invalid(format!("{what} requires a 4x4 two-qubit matrix")));
    }
    Ok(())
}

fn m2(a: BigRational, b: BigRational, c: BigRational, d: BigRational) -> RationalMatrix {
    RationalMatrix {
        rows: 2,
        cols: 2,
        data: vec![vec![a, b], vec![c, d]],
    }
}

/// Trace out the first qubit of a 4x4 operator (basis `|ab>`, `a` major).
pub fn partial_trace_a(m: &RationalMatrix) -> Outcome<RationalMatrix> {
    require_4x4(m, "partial_trace_a")?;
    let d = &m.data;
    Ok(m2(
        &d[0][0] + &d[2][2],
        &d[0][1] + &d[2][3],
        &d[1][0] + &d[3][2],
        &d[1][1] + &d[3][3],
    ))
}

/// Trace out the second qubit of a 4x4 operator.
pub fn partial_trace_b(m: &RationalMatrix) -> Outcome<RationalMatrix> {
    require_4x4(m, "partial_trace_b")?;
    let d = &m.data;
    Ok(m2(
        &d[0][0] + &d[1][1],
        &d[0][2] + &d[1][3],
        &d[2][0] + &d[3][1],
        &d[2][2] + &d[3][3],
    ))
}

/// `Tr_b(X) ⊗ Tr_a(X)`.
pub fn product_retract_4x4(m: &RationalMatrix) -> Outcome<RationalMatrix> {
    Ok(matrix_kron(&partial_trace_b(m)?, &partial_trace_a(m)?))
}

/// `X - Tr_b(X) ⊗ Tr_a(X)`.
pub fn correlation_defect_op_4x4(m: &RationalMatrix) -> Outcome<RationalMatrix> {
    m.sub(&product_retract_4x4(m)?)
}

/// Model data for the short-time check. All matrices square of one size >= 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HamiltonianTraceDefectModel {
    pub g: BigRational,
    pub v1: RationalMatrix,
    pub rho_ab_ddot: RationalMatrix,
    pub rho_a_ddot: RationalMatrix,
    pub rho_b_ddot: RationalMatrix,
    pub cross_dot_ab: RationalMatrix,
    pub r2_base: RationalMatrix,
}

impl HamiltonianTraceDefectModel {
    pub fn new(
        g: BigRational,
        v1: RationalMatrix,
        rho_ab_ddot: RationalMatrix,
        rho_a_ddot: RationalMatrix,
        rho_b_ddot: RationalMatrix,
        cross_dot_ab: RationalMatrix,
        r2_base: RationalMatrix,
    ) -> Outcome<Self> {
        if g.is_negative() {
            return Err(Refused::invalid("Interaction norm bound g must be non-negative"));
        }
        let dim = v1.rows;
        if dim < 2 || v1.cols != dim {
            return Err(Refused::invalid("Operator matrices must be square with dimension >= 2"));
        }
        for m in [&rho_ab_ddot, &rho_a_ddot, &rho_b_ddot, &cross_dot_ab, &r2_base] {
            if m.rows != dim || m.cols != dim {
                return Err(Refused::invalid(
                    "All operator matrices in HamiltonianTraceDefectModel must share dimension",
                ));
            }
        }
        Ok(Self {
            g,
            v1,
            rho_ab_ddot,
            rho_a_ddot,
            rho_b_ddot,
            cross_dot_ab,
            r2_base,
        })
    }

    /// `t^2 * r2_base`.
    pub fn remainder_at(&self, t: &BigRational) -> RationalMatrix {
        self.r2_base.scale(&(t * t))
    }
}

/// Values recorded by an accepted check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShortTimeDefectCertificate {
    pub g: BigRational,
    pub t: BigRational,
    pub initial_defect_rate: BigRational,
    pub correlation_second_deriv_norm: BigRational,
    pub remainder_norm: BigRational,
    pub scalar_remainder_shift: BigRational,
    pub trace_defect: BigRational,
    pub lower_bound: BigRational,
    pub positive_window: bool,
}

/// Check the model's entrywise-l1 inequalities at time `t >= 0` and record
/// `D = |t v1 + t^2 r2_base|_1` against `|v1|_1 t - 24 g^2 t^2`.
///
/// Refusals: `InvalidInput` for `t < 0`; `ScopeViolation` if
/// `|rho_ab''| > 24 g^2`, `|rho_a''| > 8 g^2`, `|rho_b''| > 8 g^2` or
/// `|cross| > 4 g^2`; `CertificateMismatch` if
/// `|F''| > 48 g^2` with `F'' = rho_ab'' - (rho_a'' + 2 cross + rho_b'')`, if
/// `2 |t^2 r2_base| > |F''| t^2`, or if `D - |v1| t < -24 g^2 t^2`.
pub fn certify_hamiltonian_short_time_defect(
    model: &HamiltonianTraceDefectModel,
    t: &BigRational,
) -> Outcome<ShortTimeDefectCertificate> {
    if t.is_negative() {
        return Err(Refused::invalid("Time t must be non-negative"));
    }
    let n1 = matrix_entrywise_l1;
    let g2 = &model.g * &model.g;
    let scope = |msg: String| Refused::new(RefusalCode::ScopeViolation, msg);
    let bound2 = q(SECOND_ORDER_COMMUTATOR_FACTOR_2) * &g2;
    let bound1 = q(SECOND_ORDER_COMMUTATOR_FACTOR_1) * &g2;
    let n_ab = n1(&model.rho_ab_ddot);
    if n_ab > bound2 {
        return Err(scope(format!(
            "Two-site second derivative norm {n_ab} exceeds 24 * g^2 = {bound2}"
        )));
    }
    let n_a = n1(&model.rho_a_ddot);
    if n_a > bound1 {
        return Err(scope(format!("Site-a second derivative norm {n_a} exceeds 8 * g^2 = {bound1}")));
    }
    let n_b = n1(&model.rho_b_ddot);
    if n_b > bound1 {
        return Err(scope(format!("Site-b second derivative norm {n_b} exceeds 8 * g^2 = {bound1}")));
    }
    let two_g = q(FIRST_ORDER_COMMUTATOR_FACTOR_1) * &model.g;
    let max_cross = &two_g * &two_g;
    let n_cross = n1(&model.cross_dot_ab);
    if n_cross > max_cross {
        return Err(scope(format!(
            "Cross velocity product norm {n_cross} exceeds 4 * g^2 = {max_cross}"
        )));
    }

    let prod = model
        .rho_a_ddot
        .add(&model.cross_dot_ab.scale(&q(2)))?
        .add(&model.rho_b_ddot)?;
    let corr = model.rho_ab_ddot.sub(&prod)?;
    let n_corr = n1(&corr);
    let mismatch = |msg: String| Refused::new(RefusalCode::CertificateMismatch, msg);
    if n_corr > q(2 * REMAINDER_FACTOR_1) * &g2 {
        return Err(mismatch(format!(
            "Correlation second derivative norm {n_corr} exceeds 48 * g^2"
        )));
    }
    let t2 = t * t;
    let r2_t = model.remainder_at(t);
    let n_r2 = n1(&r2_t);
    if q(2) * &n_r2 > &n_corr * &t2 {
        return Err(mismatch(format!(
            "Taylor remainder norm violates integral remainder bound: 2 * {n_r2} > {n_corr} * t^2"
        )));
    }
    let nu = n1(&model.v1);
    let jet = model.v1.scale(t).add(&r2_t)?;
    let d_e = n1(&jet);
    let scalar_r2 = &d_e - &nu * t;
    let envelope = q(REMAINDER_FACTOR_1) * &g2 * &t2;
    let lower = &nu * t - &envelope;
    if scalar_r2 < -envelope.clone() || d_e < lower {
        return Err(mismatch("Discharged remainder envelope or lower bound failed".into()));
    }
    let positive_window = envelope < &nu * t && d_e.is_positive();
    Ok(ShortTimeDefectCertificate {
        g: model.g.clone(),
        t: t.clone(),
        initial_defect_rate: nu,
        correlation_second_deriv_norm: n_corr,
        remainder_norm: n_r2,
        scalar_remainder_shift: scalar_r2,
        trace_defect: d_e,
        lower_bound: lower,
        positive_window,
    })
}

/// 2x2 fixture: `v1 = [H, rho0]` with `H = [[0,1],[-1,0]]`,
/// `rho0 = diag(13, -13)`; the other matrices are literals.
pub fn build_concrete_two_site_hamiltonian_model() -> HamiltonianTraceDefectModel {
    let h = RationalMatrix::from_i64(&[&[0, 1], &[-1, 0]]);
    let rho0 = RationalMatrix::from_i64(&[&[13, 0], &[0, -13]]);
    let v1 = matrix_commutator(&h, &rho0).expect("2x2");
    HamiltonianTraceDefectModel::new(
        q(1),
        v1,
        RationalMatrix::from_i64(&[&[0, 12], &[12, 0]]),
        RationalMatrix::from_i64(&[&[0, -4], &[-4, 0]]),
        RationalMatrix::from_i64(&[&[0, -4], &[-4, 0]]),
        RationalMatrix::from_i64(&[&[0, -2], &[-2, 0]]),
        RationalMatrix::from_i64(&[&[0, 12], &[12, 0]]),
    )
    .expect("valid fixture")
}

fn h_ab_26() -> RationalMatrix {
    RationalMatrix::from_i64(&[&[0, 0, 0, 26], &[0, 0, 0, 0], &[0, 0, 0, 0], &[-26, 0, 0, 0]])
}

/// 4x4 fixture: `v1 = [H_ab, |00><00|]`; the second-derivative and cross
/// matrices are literal Kronecker products, and `r2_base = rho_ab''`.
pub fn build_concrete_4x4_two_qubit_hamiltonian_model() -> HamiltonianTraceDefectModel {
    let p0 = RationalMatrix::from_i64(&[&[1, 0], &[0, 0]]);
    let rho_ab0 = matrix_kron(&p0, &p0);
    let v1 = matrix_commutator(&h_ab_26(), &rho_ab0).expect("4x4");
    let rho_ab_ddot =
        RationalMatrix::from_i64(&[&[0, 0, 0, 12], &[0, 0, 0, 0], &[0, 0, 0, 0], &[12, 0, 0, 0]]);
    let rho_a_ddot = matrix_kron(&RationalMatrix::from_i64(&[&[-4, 0], &[0, 4]]), &p0);
    let rho_b_ddot = matrix_kron(&p0, &RationalMatrix::from_i64(&[&[0, -4], &[-4, 0]]));
    let cross = matrix_kron(
        &RationalMatrix::from_i64(&[&[0, 2], &[0, 0]]),
        &RationalMatrix::from_i64(&[&[0, -2], &[0, 0]]),
    );
    HamiltonianTraceDefectModel::new(
        q(1),
        v1,
        rho_ab_ddot.clone(),
        rho_a_ddot,
        rho_b_ddot,
        cross,
        rho_ab_ddot,
    )
    .expect("valid fixture")
}

/// 3-qubit fixture: `v1 = Tr_{not 0,1}[H_01 + H_12 + H_02, |000><000|]` with
/// each `H_e` the 4x4 `H_ab` above; the other matrices are the 4x4 fixture's.
pub fn build_concrete_8x8_multi_edge_lattice_model() -> HamiltonianTraceDefectModel {
    let p0 = RationalMatrix::from_i64(&[&[1, 0], &[0, 0]]);
    let rho8 = matrix_kron_n(&[p0.clone(), p0.clone(), p0]).expect("non-empty");
    let mut terms = BTreeMap::new();
    for e in [(0, 1), (1, 2), (0, 2)] {
        terms.insert(e, h_ab_26());
    }
    let h = multi_edge_hamiltonian_sum(&terms, 3).expect("valid edges");
    let v1 = partial_trace_except_pair(&matrix_commutator(&h, &rho8).expect("8x8"), 3, 0, 1)
        .expect("valid pair");
    let base = build_concrete_4x4_two_qubit_hamiltonian_model();
    HamiltonianTraceDefectModel { v1, ..base }
}

fn full_index(n: usize, u: usize, v: usize, bu: usize, bv: usize, env: &[usize], mask: usize) -> usize {
    let mut idx = (bu << (n - 1 - u)) | (bv << (n - 1 - v));
    for (bit, &site) in env.iter().enumerate() {
        idx |= ((mask >> bit) & 1) << (n - 1 - site);
    }
    idx
}

/// Trace out every qubit except `i, j` of a `2^N x 2^N` operator (qubit 0 is
/// the most significant bit); the result is ordered `(min(i,j), max(i,j))`.
pub fn partial_trace_except_pair(
    m: &RationalMatrix,
    n_sites: usize,
    i: usize,
    j: usize,
) -> Outcome<RationalMatrix> {
    if n_sites < 2 {
        return Err(Refused::invalid("n_sites must be >= 2"));
    }
    if i >= n_sites || j >= n_sites || i == j {
        return Err(Refused::invalid(format!(
            "Sites (i={i}, j={j}) must be distinct and in [0, {n_sites})"
        )));
    }
    if n_sites >= usize::BITS as usize {
        return Err(Refused::invalid("n_sites too large for an explicit matrix"));
    }
    let dim = 1usize << n_sites;
    if m.rows != dim || m.cols != dim {
        return Err(Refused::invalid(format!(
            "Expected {dim}x{dim} matrix for {n_sites} qubits, got {}x{}",
            m.rows, m.cols
        )));
    }
    let (u, v) = (i.min(j), i.max(j));
    let env: Vec<usize> = (0..n_sites).filter(|&s| s != u && s != v).collect();
    let mut out = RationalMatrix::zeros(4, 4);
    for ru in 0..2 {
        for rv in 0..2 {
            for cu in 0..2 {
                for cv in 0..2 {
                    let mut total = BigRational::zero();
                    for mask in 0..(1usize << env.len()) {
                        let r = full_index(n_sites, u, v, ru, rv, &env, mask);
                        let c = full_index(n_sites, u, v, cu, cv, &env, mask);
                        total += &m.data[r][c];
                    }
                    out.data[(ru << 1) | rv][(cu << 1) | cv] = total;
                }
            }
        }
    }
    Ok(out)
}

/// `d_v = |{f in E : v in f}|`.
pub fn vertex_degree(edges: &[(i64, i64)], vertex: i64) -> usize {
    edges.iter().filter(|(u, v)| *u == vertex || *v == vertex).count()
}

/// Number of other listed edges (exact tuple compare) sharing a vertex with
/// `edge`.
pub fn edge_degree(edges: &[(i64, i64)], edge: (i64, i64)) -> Outcome<usize> {
    let (a, b) = edge;
    if a == b {
        return Err(Refused::invalid(
            "Self-loop edge is not allowed in a simple interaction graph",
        ));
    }
    Ok(edges
        .iter()
        .filter(|&&e| e != edge)
        .filter(|(u, v)| *u == a || *u == b || *v == a || *v == b)
        .count())
}

/// `2 deg(e)`, after checking `deg(e) = d_a + d_b - 2` when `edge` occurs
/// exactly once in `edges` (in either orientation).
pub fn graph_degree_factor(edges: &[(i64, i64)], edge: (i64, i64)) -> Outcome<usize> {
    let (a, b) = edge;
    let deg = edge_degree(edges, edge)?;
    let da = vertex_degree(edges, a);
    let db = vertex_degree(edges, b);
    let self_count = edges
        .iter()
        .filter(|&&(u, v)| (u == a && v == b) || (u == b && v == a))
        .count();
    if self_count == 1 && deg + 2 != da + db {
        return Err(Refused::invalid(format!(
            "Graph degree identity violated: deg_G(e)={deg} != d_a+d_b-2={}",
            da as i64 + db as i64 - 2
        )));
    }
    Ok(2 * deg)
}

/// Embed a 4x4 operator on qubits `u < v` into `2^N x 2^N` as `h ⊗ I` on the
/// other qubits.
pub fn embed_two_site_operator(
    h_uv: &RationalMatrix,
    n_sites: usize,
    u: usize,
    v: usize,
) -> Outcome<RationalMatrix> {
    require_4x4(h_uv, "h_uv")?;
    if n_sites < 2 || !(u < v && v < n_sites) {
        return Err(Refused::invalid(format!(
            "Requires 0 <= u < v < n_sites (got u={u}, v={v}, n_sites={n_sites})"
        )));
    }
    if n_sites >= usize::BITS as usize {
        return Err(Refused::invalid("n_sites too large for an explicit matrix"));
    }
    let dim = 1usize << n_sites;
    let env: Vec<usize> = (0..n_sites).filter(|&s| s != u && s != v).collect();
    let mut out = RationalMatrix::zeros(dim, dim);
    for ru in 0..2 {
        for rv in 0..2 {
            for cu in 0..2 {
                for cv in 0..2 {
                    let val = &h_uv.data[(ru << 1) | rv][(cu << 1) | cv];
                    if val.is_zero() {
                        continue;
                    }
                    for mask in 0..(1usize << env.len()) {
                        let r = full_index(n_sites, u, v, ru, rv, &env, mask);
                        let c = full_index(n_sites, u, v, cu, cv, &env, mask);
                        out.data[r][c] = val.clone();
                    }
                }
            }
        }
    }
    Ok(out)
}

/// `sum_f H_f` with each 4x4 term embedded on its edge `(u, v)`, `u < v`.
pub fn multi_edge_hamiltonian_sum(
    edge_terms: &BTreeMap<(usize, usize), RationalMatrix>,
    n_sites: usize,
) -> Outcome<RationalMatrix> {
    if n_sites < 2 {
        return Err(Refused::invalid("n_sites must be >= 2"));
    }
    if n_sites >= usize::BITS as usize {
        return Err(Refused::invalid("n_sites too large for an explicit matrix"));
    }
    let dim = 1usize << n_sites;
    let mut total = RationalMatrix::zeros(dim, dim);
    for (&(u, v), h) in edge_terms {
        total = total.add(&embed_two_site_operator(h, n_sites, u, v)?)?;
    }
    Ok(total)
}

/// `2 |O| * T` where `T` is the trapezoid-rule integral of the per-step sums
/// of `edge_rates` over strictly increasing `time_steps`. Zero for fewer than
/// two steps. This is the quadrature only; it does not bound anything about a
/// physical evolution unless the caller's rates do.
pub fn trapezoidal_defect_bound(
    edge_rates: &[Vec<BigRational>],
    time_steps: &[BigRational],
    op_norm: &BigRational,
) -> Outcome<BigRational> {
    if op_norm.is_negative() {
        return Err(Refused::invalid("Observable operator norm cannot be negative"));
    }
    if time_steps.len() != edge_rates.len() {
        return Err(Refused::invalid("time_steps length must match edge_rates length"));
    }
    if time_steps.len() < 2 {
        return Ok(BigRational::zero());
    }
    for w in time_steps.windows(2) {
        if w[1] <= w[0] {
            return Err(Refused::invalid(format!(
                "Non-monotone time steps: {} followed by {}",
                w[0], w[1]
            )));
        }
    }
    let half = BigRational::new(1.into(), 2.into());
    let mut integral = BigRational::zero();
    for i in 0..time_steps.len() - 1 {
        let dt = &time_steps[i + 1] - &time_steps[i];
        let s0: BigRational = edge_rates[i].iter().sum();
        let s1: BigRational = edge_rates[i + 1].iter().sum();
        integral += (s0 + s1) * dt * &half;
    }
    Ok(q(2) * op_norm * integral)
}

/// Merge clusters joined by an edge whose defect exceeds `threshold`.
///
/// Edges are processed in the given order (the Python iterated a dict in
/// insertion order); a merged cluster's dimension is the product of its
/// parts' dimensions. Output order is by union-find root index, as in the
/// Python. Edge endpoints not in any cluster are ignored.
pub fn adapt_cluster_partition(
    clusters: &[QuantumCluster],
    edge_defects: &[((i64, i64), BigRational)],
    threshold: &BigRational,
) -> Vec<QuantumCluster> {
    let mut site_to_cluster: BTreeMap<i64, usize> = BTreeMap::new();
    for (idx, c) in clusters.iter().enumerate() {
        for &s in &c.sites {
            site_to_cluster.insert(s, idx);
        }
    }
    let mut parent: Vec<usize> = (0..clusters.len()).collect();
    fn find(parent: &mut [usize], i: usize) -> usize {
        if parent[i] != i {
            let r = find(parent, parent[i]);
            parent[i] = r;
        }
        parent[i]
    }
    for ((u, v), defect) in edge_defects {
        if defect > threshold {
            let (a, b) = ((*u).min(*v), (*u).max(*v));
            if let (Some(&ca), Some(&cb)) = (site_to_cluster.get(&a), site_to_cluster.get(&b)) {
                let ra = find(&mut parent, ca);
                let rb = find(&mut parent, cb);
                if ra != rb {
                    parent[rb] = ra;
                }
            }
        }
    }
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for idx in 0..clusters.len() {
        let r = find(&mut parent, idx);
        groups.entry(r).or_default().push(idx);
    }
    groups
        .values()
        .map(|members| {
            let mut sites: Vec<i64> = members.iter().flat_map(|&i| clusters[i].sites.clone()).collect();
            sites.sort_unstable();
            sites.dedup();
            let dim = members
                .iter()
                .fold(BigUint::one(), |acc, &i| acc * &clusters[i].dim);
            QuantumCluster { sites, dim }
        })
        .collect()
}
