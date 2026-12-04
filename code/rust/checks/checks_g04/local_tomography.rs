//! Exact checks for local tomography and tensor composition (the census and count results
//! that accompany fm/lean/Math/WitnessedDifference/LocalTomographyTensor.lean). Port of the former
//! `scripts/check_local_tomography.py`. Every figure is FINITE_COMPUTATION over integers and
//! `BigRational`.
//!
//! Sources (read-only references at pinned revisions; reconstructed from the stated claims):
//! TFQM 127b1519ded2786543d727ecb666dcdf079c1795 (finite_probability/complex_selection.rs,
//! qm/complex_selection.py, qm/axiom_selection.py, qm/tensor_composition.py,
//! qm/higher_entangle.py, dag/derivations/27_tensor_composition) and PFP
//! 8050c66900899771766f33e8f5fdd200b7dd9120 (operational_axiom_selection.rs,
//! composition_tomography.rs, descent_census.rs).
//!
//! What is computed (each a named case):
//! 1. counts: K_d(n) = n + d*C(n,2); 4(K_d(nm) - K_d(n)K_d(m)) = d(2-d)nm(n-1)(m-1) for d in
//!    0..7, n, m in 1..6; the party table for local dimension 2..5 and 2..3 parties.
//! 2. spans: rank of the Kronecker products of local Hermitian bases over R, C, H (2 x 2
//!    local), raw and Hermitian-projected.
//! 3. real witness: Delta = Y (x) Y, rho+- = (I +- Delta)/4, equal on all nine products of
//!    the real symmetric basis, +-1 on Delta; the PFP pair I/4 +- Delta/8.
//! 4. fiducials: the d^2 fiducial projectors over Q(i) (d = 1..4) and their products.
//! 5. tomographic basis: the 16 two-qubit product projectors have nonsingular coordinate
//!    and trace-pairing matrices.
//! 6. gates: controlled shifts, the Bell partial transpose, twisted and dephased gates and
//!    their calibration tables.
//! 7. witness: F = I/2 - rho_B gives -1/2 on rho_B and 0 on rho_C.
//! 8. hidden coordinates: (rho, 0) and (0, rho) agree on every product test of the fiducial
//!    frame and are separated by the first-summand trace.
//! 9. tiles: the Tiles UPB in C^3 (x) C^3 and the state rho = (I - sum P_k)/4. Entanglement
//!    then follows from the range criterion, which is cited, not computed.
//!
//! Refusals: a wrong span tuple, a one-entry mutation of Delta, a non-unitary shift, a forged
//! count, an extendible product set, a non-orthogonal Tiles set and a negative dimension.
//! (The Python original also refused float and bool matrix entries; exact entry types make
//! those inputs unrepresentable here.)
//!
//! Not computed: irrational versions; quaternionic composite rules; any classification of
//! operational theories; the general-dimension tensor reconstruction.

use crate::cli::CaseRow;
use crate::exact::{comb, det_exact, qi, qr, rank_exact, refuse, Fail, Mat, Res, Q};
use crate::pyjson::{obj, s, J};
use crate::req;
use num_traits::{One, Signed, Zero};

// ---------------------------------------------------------------- exact scalars

/// Gaussian rational re + i im.
#[derive(Clone, Debug, PartialEq)]
pub struct G {
    pub re: Q,
    pub im: Q,
}

impl G {
    pub fn new(re: Q, im: Q) -> G {
        G { re, im }
    }
    pub fn int(re: i64) -> G {
        G { re: qi(re), im: Q::zero() }
    }
    pub fn real(re: Q) -> G {
        G { re, im: Q::zero() }
    }
    pub fn i() -> G {
        G { re: Q::zero(), im: Q::one() }
    }
    pub fn zero() -> G {
        G::int(0)
    }
    pub fn add(&self, o: &G) -> G {
        G { re: &self.re + &o.re, im: &self.im + &o.im }
    }
    pub fn neg(&self) -> G {
        G { re: -&self.re, im: -&self.im }
    }
    pub fn mul(&self, o: &G) -> G {
        G { re: &self.re * &o.re - &self.im * &o.im, im: &self.re * &o.im + &self.im * &o.re }
    }
    pub fn conj(&self) -> G {
        G { re: self.re.clone(), im: -&self.im }
    }
    pub fn norm_sq(&self) -> Q {
        &self.re * &self.re + &self.im * &self.im
    }
}

/// Rational quaternion w + x i + y j + z k.
#[derive(Clone, Debug, PartialEq)]
pub struct H(pub [Q; 4]);

impl H {
    pub fn unit(k: usize) -> H {
        let mut c = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
        c[k] = Q::one();
        H(c)
    }
}

/// The operations the span census needs from a division algebra over Q.
pub trait Scalar: Clone + PartialEq {
    fn szero() -> Self;
    fn sone() -> Self;
    /// A real basis of the algebra, the unit first.
    fn units() -> Vec<Self>;
    fn sconj(&self) -> Self;
    fn smul(&self, o: &Self) -> Self;
    fn sadd(&self, o: &Self) -> Self;
    fn shalf(&self) -> Self;
    fn coords(&self) -> Vec<Q>;
}

impl Scalar for Q {
    fn szero() -> Q {
        num_traits::Zero::zero()
    }
    fn sone() -> Q {
        num_traits::One::one()
    }
    fn units() -> Vec<Q> {
        vec![num_traits::One::one()]
    }
    fn sconj(&self) -> Q {
        self.clone()
    }
    fn smul(&self, o: &Q) -> Q {
        self * o
    }
    fn sadd(&self, o: &Q) -> Q {
        self + o
    }
    fn shalf(&self) -> Q {
        self / qi(2)
    }
    fn coords(&self) -> Vec<Q> {
        vec![self.clone()]
    }
}

impl Scalar for G {
    fn szero() -> G {
        G::int(0)
    }
    fn sone() -> G {
        G::int(1)
    }
    fn units() -> Vec<G> {
        vec![G::int(1), G::i()]
    }
    fn sconj(&self) -> G {
        G::conj(self)
    }
    fn smul(&self, o: &G) -> G {
        G::mul(self, o)
    }
    fn sadd(&self, o: &G) -> G {
        G::add(self, o)
    }
    fn shalf(&self) -> G {
        G { re: &self.re / qi(2), im: &self.im / qi(2) }
    }
    fn coords(&self) -> Vec<Q> {
        vec![self.re.clone(), self.im.clone()]
    }
}

impl Scalar for H {
    fn szero() -> H {
        H([Q::zero(), Q::zero(), Q::zero(), Q::zero()])
    }
    fn sone() -> H {
        H::unit(0)
    }
    fn units() -> Vec<H> {
        (0..4).map(H::unit).collect()
    }
    fn sconj(&self) -> H {
        let [w, x, y, z] = &self.0;
        H([w.clone(), -x, -y, -z])
    }
    fn smul(&self, o: &H) -> H {
        let [w, x, y, z] = &self.0;
        let [t, u, v, r] = &o.0;
        H([
            w * t - x * u - y * v - z * r,
            w * u + x * t + y * r - z * v,
            w * v - x * r + y * t + z * u,
            w * r + x * v - y * u + z * t,
        ])
    }
    fn sadd(&self, o: &H) -> H {
        H([&self.0[0] + &o.0[0], &self.0[1] + &o.0[1], &self.0[2] + &o.0[2], &self.0[3] + &o.0[3]])
    }
    fn shalf(&self) -> H {
        let h = qr(1, 2);
        H([&self.0[0] * &h, &self.0[1] * &h, &self.0[2] * &h, &self.0[3] * &h])
    }
    fn coords(&self) -> Vec<Q> {
        self.0.to_vec()
    }
}

// ---------------------------------------------------------------- matrices over Q(i)

pub type GM = Vec<Vec<G>>;

pub fn gvec(v: &[i64]) -> Vec<G> {
    v.iter().map(|&x| G::int(x)).collect()
}

pub fn basis_vec(n: usize, k: usize) -> Vec<G> {
    (0..n).map(|j| G::int((j == k) as i64)).collect()
}

pub fn mmul(a: &GM, b: &GM) -> GM {
    let cols = b.first().map_or(0, |r| r.len());
    a.iter().map(|row| (0..cols).map(|j| (0..b.len()).fold(G::zero(), |acc, k| acc.add(&row[k].mul(&b[k][j])))).collect()).collect()
}

pub fn adj(a: &GM) -> GM {
    let cols = a.first().map_or(0, |r| r.len());
    (0..cols).map(|i| (0..a.len()).map(|j| a[j][i].conj()).collect()).collect()
}

pub fn kron(a: &GM, b: &GM) -> GM {
    let mut out = Vec::new();
    for ra in a {
        for rb in b {
            out.push(ra.iter().flat_map(|x| rb.iter().map(move |y| x.mul(y))).collect());
        }
    }
    out
}

pub fn outer(v: &[G]) -> GM {
    v.iter().map(|x| v.iter().map(|y| x.mul(&y.conj())).collect()).collect()
}

pub fn scale(c: &Q, a: &GM) -> GM {
    let c = G::real(c.clone());
    a.iter().map(|r| r.iter().map(|x| c.mul(x)).collect()).collect()
}

pub fn madd(a: &GM, b: &GM) -> GM {
    a.iter().zip(b).map(|(r, t)| r.iter().zip(t).map(|(x, y)| x.add(y)).collect()).collect()
}

pub fn ident(n: usize) -> GM {
    (0..n).map(|i| basis_vec(n, i)).collect()
}

pub fn trace(a: &GM) -> G {
    (0..a.len()).fold(G::zero(), |acc, i| acc.add(&a[i][i]))
}

/// tr(a b).
pub fn pairing(a: &GM, b: &GM) -> G {
    trace(&mmul(a, b))
}

pub fn conjugate_by(u: &GM, a: &GM) -> GM {
    mmul(&mmul(u, a), &adj(u))
}

/// <v| a |v>.
pub fn quad(a: &GM, v: &[G]) -> G {
    pairing(a, &outer(v))
}

/// Real coordinates of a Hermitian matrix: the diagonal, then re and im of the upper entries.
pub fn herm_coords(a: &GM) -> Res<Vec<Q>> {
    if a != &adj(a) {
        return refuse("Hermitian matrix required");
    }
    let d = a.len();
    let mut out: Vec<Q> = (0..d).map(|i| a[i][i].re.clone()).collect();
    for i in 0..d {
        for j in i + 1..d {
            out.push(a[i][j].re.clone());
            out.push(a[i][j].im.clone());
        }
    }
    Ok(out)
}

/// Partial transpose on the first factor of an (n m) x (n m) matrix.
pub fn pt_a(a: &GM, n: usize, m: usize) -> Res<GM> {
    if a.len() != n * m {
        return refuse("bipartite shape mismatch");
    }
    Ok((0..n * m).map(|i| (0..n * m).map(|j| a[(j / m) * m + i % m][(i / m) * m + j % m].clone()).collect()).collect())
}

/// |a, b> -> |a, a + b mod m>.
pub fn controlled_shift(n: i64, m: i64) -> Res<GM> {
    if n < 1 || m < 1 {
        return refuse("positive integer dimensions required");
    }
    let (n, m) = (n as usize, m as usize);
    Ok((0..n * m).map(|i| (0..n * m).map(|j| G::int((i == (j / m) * m + (j % m + j / m) % m) as i64)).collect()).collect())
}

pub fn verify_unitary(u: &GM) -> Res<()> {
    if mmul(&adj(u), u) != ident(u.len()) {
        return refuse("not unitary");
    }
    Ok(())
}

// ---------------------------------------------------------------- 1. counts

/// K_d(n) = n + d C(n, 2).
pub fn k_dim(d: i64, n: i64) -> Res<i64> {
    if d < 0 || n < 0 {
        return refuse("natural numbers required");
    }
    Ok(n + d * comb(n as u64, 2) as i64)
}

pub fn verify_count_claim(d: i64, n: i64, value: i64) -> Res<()> {
    let k = k_dim(d, n)?;
    if k != value {
        return refuse(format!("count claim K_{d}({n}) = {value} is false (it is {k})"));
    }
    Ok(())
}

const DIM: [(&str, i64); 4] = [("classical", 0), ("real", 1), ("complex", 2), ("quaternionic", 4)];

fn c2(n: i64) -> i64 {
    comb(n as u64, 2) as i64
}

pub fn case_counts() -> Res<J> {
    for d in 0..8 {
        for n in 1..7 {
            for m in 1..7 {
                let lhs = 4 * (k_dim(d, n * m)? - k_dim(d, n)? * k_dim(d, m)?);
                req!(lhs == d * (2 - d) * n * m * (n - 1) * (m - 1));
                if [1, 2, 4].contains(&d) {
                    req!((lhs == 0) == (d == 2 || n == 1 || m == 1));
                }
            }
        }
    }
    let mut table: Vec<(String, Vec<(&str, (i64, i64))>)> = Vec::new();
    for dl in 2i64..6 {
        for parties in [2u32, 3] {
            let mut row = Vec::new();
            for (name, d) in DIM {
                row.push((name, (k_dim(d, dl)?.pow(parties), k_dim(d, dl.pow(parties))?)));
            }
            let holds: Vec<&str> = row.iter().filter(|(_, (p, j))| p == j).map(|(nm, _)| *nm).collect();
            req!(holds == ["classical", "complex"], "local tomography holds for {holds:?} at d={dl}, parties={parties}");
            table.push((format!("d{dl}_p{parties}"), row));
        }
    }
    let expect: [((&str, &str), (i64, i64)); 9] = [
        (("d2_p2", "complex"), (16, 16)),
        (("d2_p2", "real"), (9, 10)),
        (("d2_p2", "quaternionic"), (36, 28)),
        (("d2_p3", "complex"), (64, 64)),
        (("d2_p3", "real"), (27, 36)),
        (("d2_p3", "quaternionic"), (216, 120)),
        (("d3_p2", "complex"), (81, 81)),
        (("d3_p2", "real"), (36, 45)),
        (("d3_p2", "quaternionic"), (225, 153)),
    ];
    for ((key, name), val) in expect {
        let got = table.iter().find(|(k, _)| k == key).and_then(|(_, row)| row.iter().find(|(nm, _)| *nm == name)).map(|(_, v)| *v);
        req!(got == Some(val), "{key}:{name} is {got:?}");
    }
    for a in 2..6 {
        for b in 2..6 {
            req!(k_dim(1, a * b)? - k_dim(1, a)? * k_dim(1, b)? == c2(a) * c2(b));
            req!(k_dim(4, a)? * k_dim(4, b)? - k_dim(4, a * b)? == 8 * c2(a) * c2(b));
        }
    }
    for n in 0..20 {
        req!(k_dim(1, n)? != 9);
    }
    for n in 0..40 {
        req!(k_dim(4, n)? != 36);
    }
    req!(k_dim(1, 9)? == k_dim(1, 3)?.pow(2) + c2(3).pow(2) && k_dim(1, 9)? == 45 && k_dim(1, 9)? != k_dim(1, 3)?.pow(2));
    Ok(obj(vec![
        ("identity_cases", J::Int(8 * 36)),
        (
            "legacy_figures",
            J::Obj(expect.iter().map(|((k, n), v)| (format!("{k}:{n}"), J::Tuple(vec![J::Int(v.0), J::Int(v.1)]))).collect()),
        ),
        ("real_qutrit_deficit", s("K1(9) = 45 = K1(3)^2 + 9")),
    ]))
}

// ---------------------------------------------------------------- 2. span census

/// The Hermitian n x n matrix units over a division algebra: n diagonal ones, then for each
/// i < j and each algebra unit u the matrix with u at (i, j) and its conjugate at (j, i).
pub fn herm_basis<S: Scalar>(n: usize) -> Vec<Vec<Vec<S>>> {
    let mut out = Vec::new();
    for i in 0..n {
        let mut a = vec![vec![S::szero(); n]; n];
        a[i][i] = S::sone();
        out.push(a);
    }
    for i in 0..n {
        for j in i + 1..n {
            for u in S::units() {
                let mut a = vec![vec![S::szero(); n]; n];
                a[j][i] = u.sconj();
                a[i][j] = u;
                out.push(a);
            }
        }
    }
    out
}

fn skron<S: Scalar>(a: &[Vec<S>], b: &[Vec<S>]) -> Vec<Vec<S>> {
    let mut out = Vec::new();
    for ra in a {
        for rb in b {
            out.push(ra.iter().flat_map(|x| rb.iter().map(move |y| x.smul(y))).collect());
        }
    }
    out
}

fn sadj<S: Scalar>(a: &[Vec<S>]) -> Vec<Vec<S>> {
    (0..a.len()).map(|i| (0..a.len()).map(|j| a[j][i].sconj()).collect()).collect()
}

fn sflat<S: Scalar>(a: &[Vec<S>]) -> Vec<Q> {
    a.iter().flat_map(|r| r.iter().flat_map(|x| x.coords())).collect()
}

pub type SpanTuple = (usize, usize, usize, usize, usize);

fn span_report_over<S: Scalar>() -> SpanTuple {
    let b = herm_basis::<S>(2);
    let mut prods = Vec::new();
    for x in &b {
        for y in &b {
            prods.push(skron(x, y));
        }
    }
    let projected: Vec<Vec<Vec<S>>> = prods
        .iter()
        .map(|a| a.iter().zip(sadj(a)).map(|(r, t)| r.iter().zip(&t).map(|(p, q)| p.sadd(q).shalf()).collect()).collect())
        .collect();
    let raw: Mat = prods.iter().map(|a| sflat(a)).collect();
    let proj: Mat = projected.iter().map(|a| sflat(a)).collect();
    let non_hermitian = prods.iter().filter(|a| sflat(a) != sflat(&sadj(a))).count();
    (b.len(), herm_basis::<S>(4).len(), rank_exact(&raw), rank_exact(&proj), non_hermitian)
}

/// (local Hermitian dimension, joint Hermitian dimension, rank of the products, rank of
/// their Hermitian parts, number of non-Hermitian products) for 2 x 2 local matrices over
/// the division algebra of real dimension d.
pub fn span_report(d: usize) -> Res<SpanTuple> {
    match d {
        1 => Ok(span_report_over::<Q>()),
        2 => Ok(span_report_over::<G>()),
        4 => Ok(span_report_over::<H>()),
        _ => refuse("division algebra dimension must be 1, 2 or 4"),
    }
}

pub const SPAN_EXPECT: [(usize, SpanTuple); 3] = [(1, (3, 10, 9, 9, 0)), (2, (4, 16, 16, 16, 0)), (4, (6, 28, 31, 28, 6))];

fn tuple_text(t: SpanTuple) -> String {
    format!("({}, {}, {}, {}, {})", t.0, t.1, t.2, t.3, t.4)
}

pub fn verify_span_claim(d: usize, claimed: SpanTuple) -> Res<SpanTuple> {
    let got = span_report(d)?;
    if claimed != got {
        return refuse(format!("span claim {} for d={d} differs from computed {}", tuple_text(claimed), tuple_text(got)));
    }
    Ok(got)
}

pub fn case_spans() -> Res<J> {
    let mut items = Vec::new();
    for (d, t) in SPAN_EXPECT {
        let g = verify_span_claim(d, t)?;
        items.push((d.to_string(), J::Tuple(vec![J::from(g.0), J::from(g.1), J::from(g.2), J::from(g.3), J::from(g.4)])));
    }
    Ok(J::Obj(items))
}

// ---------------------------------------------------------------- 3. real witness

pub fn rmat(rows: &[&[i64]]) -> Mat {
    rows.iter().map(|r| r.iter().map(|&x| qi(x)).collect()).collect()
}

pub fn rmul(a: &Mat, b: &Mat) -> Mat {
    let cols = b.first().map_or(0, |r| r.len());
    a.iter().map(|row| (0..cols).map(|j| (0..b.len()).fold(Q::zero(), |acc, k| acc + &row[k] * &b[k][j])).collect()).collect()
}

pub fn rkron(a: &Mat, b: &Mat) -> Mat {
    let mut out = Vec::new();
    for ra in a {
        for rb in b {
            out.push(ra.iter().flat_map(|x| rb.iter().map(move |y| x * y)).collect());
        }
    }
    out
}

/// tr(a b) for square real matrices of the same size.
pub fn rtr(a: &Mat, b: &Mat) -> Q {
    let n = a.len();
    let mut acc = Q::zero();
    for i in 0..n {
        for j in 0..n {
            acc += &a[i][j] * &b[j][i];
        }
    }
    acc
}

pub fn rident(n: usize) -> Mat {
    (0..n).map(|i| (0..n).map(|j| qi((i == j) as i64)).collect()).collect()
}

/// Every principal minor is nonnegative (positive semidefiniteness of a symmetric matrix).
pub fn principal_minors_nonneg(a: &Mat) -> bool {
    let n = a.len();
    (1u32..(1 << n)).all(|mask| {
        let ids: Vec<usize> = (0..n).filter(|i| mask >> i & 1 == 1).collect();
        let sub: Mat = ids.iter().map(|&i| ids.iter().map(|&j| a[i][j].clone()).collect()).collect();
        !det_exact(&sub).is_negative()
    })
}

pub fn y2() -> Mat {
    rmat(&[&[0, -1], &[1, 0]])
}

pub fn sym_basis() -> Vec<Mat> {
    vec![rmat(&[&[1, 0], &[0, 0]]), rmat(&[&[0, 0], &[0, 1]]), rmat(&[&[0, 1], &[1, 0]])]
}

fn lin(c_id: &Q, c_delta: &Q, delta: &Mat) -> Mat {
    (0..4).map(|i| (0..4).map(|j| (if i == j { c_id.clone() } else { Q::zero() }) + c_delta * &delta[i][j]).collect()).collect()
}

/// The hidden operator of the real two-rebit witness: symmetric, squares to I, unseen by all
/// nine real product tests; rho+- = (I +- delta)/4 are states with a Gram certificate and
/// equal local statistics. Returns (rho+, rho-).
pub fn verify_real_witness(delta: &Mat) -> Res<(Mat, Mat)> {
    if delta.len() != 4 || delta.iter().any(|r| r.len() != 4) {
        return refuse("hidden operator is not a 4 x 4 matrix");
    }
    if (0..4).any(|i| (0..4).any(|j| delta[i][j] != delta[j][i])) {
        return refuse("hidden operator not symmetric");
    }
    if rmul(delta, delta) != rident(4) {
        return refuse("hidden operator does not square to I");
    }
    let basis = sym_basis();
    for a in &basis {
        for b in &basis {
            if !rtr(delta, &rkron(a, b)).is_zero() {
                return refuse("hidden operator seen by a real product");
            }
        }
    }
    let quarter = qr(1, 4);
    let plus = lin(&quarter, &quarter, delta);
    let minus = lin(&quarter, &-&quarter, delta);
    for st in [&plus, &minus] {
        let tr = (0..4).fold(Q::zero(), |acc, i| acc + &st[i][i]);
        if !tr.is_one() || !principal_minors_nonneg(st) {
            return refuse("state normalisation or positivity");
        }
        // Gram certificate: rho = 2 rho^T rho (since (I +- Delta)^2 = 2 (I +- Delta))
        let halved: Mat = st.iter().map(|r| r.iter().map(|x| x / qi(2)).collect()).collect();
        if rmul(st, st) != halved {
            return refuse("Gram certificate");
        }
    }
    for a in &basis {
        for b in &basis {
            let p = rkron(a, b);
            if rtr(&plus, &p) != rtr(&minus, &p) {
                return refuse("local statistics differ");
            }
        }
    }
    Ok((plus, minus))
}

pub fn case_real_witness() -> Res<J> {
    let delta = rkron(&y2(), &y2());
    let (plus, minus) = verify_real_witness(&delta)?;
    req!(plus != minus);
    req!(rtr(&plus, &delta) == qi(1) && rtr(&minus, &delta) == qi(-1));
    let half = qr(1, 2);
    let proj = lin(&half, &half, &delta);
    req!(rmul(&proj, &proj) == proj);
    req!(rtr(&proj, &plus) == qi(1) && rtr(&proj, &minus) == qi(0));
    let pp = lin(&qr(1, 4), &qr(1, 8), &delta);
    let pm = lin(&qr(1, 4), &qr(-1, 8), &delta);
    req!(principal_minors_nonneg(&pp) && principal_minors_nonneg(&pm));
    req!(rtr(&proj, &pp) == qr(3, 4) && rtr(&proj, &pm) == qr(1, 4));
    // orthogonal complement of the nine real products inside Sym_4: coordinates of a
    // symmetric S are its 10 upper entries; the constraints are tr(S (a (x) b)) = 0
    let mut idx = Vec::new();
    for i in 0..4 {
        for j in i..4 {
            idx.push((i, j));
        }
    }
    let basis = sym_basis();
    let mut rows: Mat = Vec::new();
    for a in &basis {
        for b in &basis {
            let p = rkron(a, b);
            rows.push(idx.iter().map(|&(i, j)| if i != j { &p[j][i] + &p[i][j] } else { p[j][i].clone() }).collect());
        }
    }
    let r = rank_exact(&rows);
    req!(r == 9 && idx.len() == 10);
    Ok(obj(vec![
        ("product_span_rank", J::from(r)),
        ("sym4_dimension", J::from(idx.len())),
        ("complement_dimension", J::from(10 - r)),
        ("rho_on_delta", J::Arr(vec![J::Int(1), J::Int(-1)])),
        ("projector_values", J::Arr(vec![s("1"), s("0")])),
        ("pfp_pair", J::Arr(vec![s("3/4"), s("1/4")])),
    ]))
}

// ---------------------------------------------------------------- 4/5. fiducials

/// The d^2 fiducial projectors: |i><i|, and for i < j the projectors on (|i> + |j>)/sqrt 2
/// and (|i> + i |j>)/sqrt 2.
pub fn fiducials(d: i64) -> Res<Vec<GM>> {
    if d < 1 {
        return refuse("positive integer dimension required");
    }
    let d = d as usize;
    let mut out: Vec<GM> = (0..d).map(|i| outer(&basis_vec(d, i))).collect();
    for i in 0..d {
        for j in i + 1..d {
            for ph in [G::int(1), G::i()] {
                let mut v = vec![G::zero(); d];
                v[i] = G::int(1);
                v[j] = ph;
                out.push(scale(&qr(1, 2), &outer(&v)));
            }
        }
    }
    Ok(out)
}

fn products(n: i64, m: i64) -> Res<Vec<GM>> {
    let (a, b) = (fiducials(n)?, fiducials(m)?);
    Ok(a.iter().flat_map(|x| b.iter().map(move |y| kron(x, y))).collect())
}

fn coords_of(mats: &[GM]) -> Res<Mat> {
    mats.iter().map(herm_coords).collect()
}

pub fn case_fiducials() -> Res<J> {
    for d in 1..=4i64 {
        let b = fiducials(d)?;
        req!(b.len() as i64 == d * d);
        req!(b.iter().all(|p| &mmul(p, p) == p && trace(p) == G::int(1)));
        req!(rank_exact(&coords_of(&b)?) as i64 == d * d);
    }
    let mut res = Vec::new();
    for (n, m) in [(1, 3), (2, 2), (2, 3), (3, 2)] {
        let r = rank_exact(&coords_of(&products(n, m)?)?);
        req!(r as i64 == (n * m) * (n * m));
        res.push((format!("{n}x{m}"), J::from(r)));
    }
    Ok(J::Obj(res))
}

pub fn case_tomographic_basis() -> Res<J> {
    let prods = products(2, 2)?;
    let dc = det_exact(&coords_of(&prods)?);
    req!(prods.iter().all(|p| prods.iter().all(|q| pairing(p, q).im.is_zero())));
    let gram: Mat = prods.iter().map(|p| prods.iter().map(|q| pairing(p, q).re).collect()).collect();
    let dg = det_exact(&gram);
    req!(!dc.is_zero() && !dg.is_zero());
    Ok(obj(vec![("functionals", J::from(prods.len())), ("coordinate_det", s(dc.to_string())), ("gram_det", s(dg.to_string()))]))
}

// ---------------------------------------------------------------- 6. gates

pub type PartialTranspose = fn(&GM, usize, usize) -> Res<GM>;

/// The outcome table of a transformation on the product fiducial frame.
pub fn calibration_table(transform: &dyn Fn(&GM) -> Res<GM>, n: i64, m: i64) -> Res<Vec<Vec<G>>> {
    let prods = products(n, m)?;
    prods.iter().map(|st| transform(st).map(|t| prods.iter().map(|e| pairing(e, &t)).collect())).collect()
}

pub fn case_gates() -> Res<J> {
    case_gates_with(pt_a)
}

/// The gate case with the partial transpose passed in, so a test can show that the checks
/// fail when it is replaced by the identity.
pub fn case_gates_with(pt: PartialTranspose) -> Res<J> {
    for (n, m) in [(1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 5)] {
        let c = controlled_shift(n, m)?;
        verify_unitary(&c)?;
        let (nu, mu) = (n as usize, m as usize);
        for a in 0..nu {
            for b in 0..mu {
                let inp = outer(&basis_vec(nu * mu, a * mu + b));
                let out = outer(&basis_vec(nu * mu, a * mu + (a + b) % mu));
                req!(conjugate_by(&c, &inp) == out, "controlled shift ({n}, {m}) on |{a},{b}>");
            }
        }
    }
    let g = |a: i64, b: i64| G::real(qr(a, b));
    let gi = |a: i64, b: i64| G::new(Q::zero(), qr(a, b));
    for (coeff, m) in [(vec![g(3, 5), gi(4, 5)], 3usize), (vec![g(1, 3), g(2, 3), gi(2, 3)], 5)] {
        let n = coeff.len();
        req!(coeff.iter().fold(Q::zero(), |acc, z| acc + z.norm_sq()).is_one());
        let inp = kron(&outer(&coeff), &outer(&basis_vec(m, 0)));
        let mut target = Vec::new();
        for a in 0..n {
            for b in 0..m {
                target.push(if a == b { coeff[a].clone() } else { G::zero() });
            }
        }
        req!(conjugate_by(&controlled_shift(n as i64, m as i64)?, &inp) == outer(&target), "Schmidt preparation for m = {m}");
    }
    let half = qr(1, 2);
    let bell = scale(&half, &outer(&gvec(&[1, 0, 0, 1])));
    let w = pt(&bell, 2, 2)?;
    let swap: GM = (0..4).map(|i| (0..4).map(|j| G::int((j == (i % 2) * 2 + i / 2) as i64)).collect()).collect();
    req!(w == scale(&half, &swap), "the Bell partial transpose is not SWAP/2");
    req!(quad(&w, &gvec(&[0, 1, -1, 0])) == G::int(-1));
    let vecs = [gvec(&[1, 0]), gvec(&[0, 1]), gvec(&[1, 1]), vec![G::int(1), G::i()], vec![g(3, 5), g(4, 5)]];
    for a in &vecs {
        for b in &vecs {
            let ov = a.iter().zip(b).fold(G::zero(), |acc, (x, y)| acc.add(&x.conj().mul(y)));
            let ab: Vec<G> = a.iter().flat_map(|x| b.iter().map(move |y| x.mul(y))).collect();
            req!(quad(&w, &ab) == G::real(ov.norm_sq() / qi(2)));
        }
    }
    let c = controlled_shift(2, 2)?;
    let seed = kron(&scale(&half, &outer(&gvec(&[1, 1]))), &outer(&gvec(&[1, 0])));
    req!(conjugate_by(&c, &seed) == bell);
    req!(quad(&conjugate_by(&adj(&c), &w), &gvec(&[0, 1, 0, -1])) == G::int(-1));
    let ordinary = |st: &GM| -> Res<GM> { Ok(conjugate_by(&c, st)) };
    let twisted = |st: &GM| -> Res<GM> { pt(&conjugate_by(&c, &pt(st, 2, 2)?), 2, 2) };
    let dephased = |st: &GM| -> Res<GM> {
        let a = conjugate_by(&c, st);
        Ok((0..4).map(|i| (0..4).map(|j| if i == j { a[i][j].clone() } else { G::zero() }).collect()).collect())
    };
    for k in 0..4 {
        let cl = outer(&basis_vec(4, k));
        req!(ordinary(&cl)? == twisted(&cl)? && ordinary(&cl)? == dephased(&cl)?, "gates differ on the classical input {k}");
    }
    let table = calibration_table(&ordinary, 2, 2)?;
    req!(table != calibration_table(&twisted, 2, 2)?, "calibration does not separate the twisted gate");
    req!(table != calibration_table(&dephased, 2, 2)?, "calibration does not separate the dephased gate");
    let pi = scale(&half, &outer(&[G::int(1), G::i()]));
    let pp = scale(&half, &outer(&gvec(&[1, 1])));
    let vals = [
        ("plus_i_ordinary", pairing(&kron(&pi, &pi), &ordinary(&seed)?), G::int(0)),
        ("plus_i_twisted", pairing(&kron(&pi, &pi), &twisted(&seed)?), G::real(half.clone())),
        ("plus_ordinary", pairing(&kron(&pp, &pp), &ordinary(&seed)?), G::real(half.clone())),
        ("plus_dephased", pairing(&kron(&pp, &pp), &dephased(&seed)?), G::real(qr(1, 4))),
    ];
    for (name, got, wanted) in &vals {
        req!(got == wanted, "{name} is {got:?}");
    }
    req!(pt(&w, 2, 2)? == bell);
    Ok(J::Obj(vals.iter().map(|(k, v, _)| (k.to_string(), s(v.re.to_string()))).collect()))
}

// ---------------------------------------------------------------- 7. witness

pub fn case_witness() -> Res<J> {
    let half = qr(1, 2);
    let rho_b = scale(&half, &outer(&gvec(&[1, 0, 0, 1])));
    let rho_c = madd(&scale(&half, &outer(&gvec(&[1, 0, 0, 0]))), &scale(&half, &outer(&gvec(&[0, 0, 0, 1]))));
    let f = madd(&scale(&half, &ident(4)), &scale(&qi(-1), &rho_b));
    let (vb, vc) = (pairing(&f, &rho_b), pairing(&f, &rho_c));
    req!(vb == G::real(qr(-1, 2)) && vc == G::int(0));
    req!((0..4).all(|i| rho_b[i][i] == rho_c[i][i]));
    // F is the partial transpose of the singlet projector
    let singlet = scale(&half, &outer(&gvec(&[0, 1, -1, 0])));
    req!(pt_a(&singlet, 2, 2)? == f);
    Ok(obj(vec![
        ("F_on_bell", s(vb.re.to_string())),
        ("F_on_mixture", s(vc.re.to_string())),
        ("source_display_on_mixture", s("1/4 (arithmetic slip at qm_071:225; the source note gives 0)")),
        ("shared_table", J::Arr((0..4).map(|i| s(rho_b[i][i].re.to_string())).collect())),
    ]))
}

// ---------------------------------------------------------------- 8. hidden coordinates

/// Doubled carrier Herm(4) x Herm(4): pi(A, B) = (A (x) B / 2, A (x) B / 2).
pub fn doubled_prepare(a: &GM, b: &GM) -> (GM, GM) {
    let half_ab = scale(&qr(1, 2), &kron(a, b));
    (half_ab.clone(), half_ab)
}

/// tau(E, F)(X1, X2) = tr((E (x) F)(X1 + X2)): the product tests see only X1 + X2.
pub fn doubled_product_test(e: &GM, f: &GM, state: &(GM, GM)) -> G {
    pairing(&kron(e, f), &madd(&state.0, &state.1))
}

/// A joint test outside the product tests: the trace of the first summand.
pub fn doubled_first_summand(state: &(GM, GM)) -> G {
    trace(&state.0)
}

pub fn case_hidden() -> Res<J> {
    let loc = fiducials(2)?;
    let zero: GM = vec![vec![G::zero(); 4]; 4];
    // product preparations give product statistics on the doubled carrier
    for a in &loc {
        for b in &loc {
            let st = doubled_prepare(a, b);
            for e in &loc {
                for f in &loc {
                    req!(doubled_product_test(e, f, &st) == pairing(e, a).mul(&pairing(f, b)));
                }
            }
        }
    }
    // (rho, 0) and (0, rho) are distinct states with identical product statistics ...
    let states: Vec<GM> = loc.iter().flat_map(|a| loc.iter().map(move |b| kron(a, b))).collect();
    for rho in &states {
        let (first, second) = ((rho.clone(), zero.clone()), (zero.clone(), rho.clone()));
        req!(first != second);
        req!(loc.iter().all(|e| loc.iter().all(|f| doubled_product_test(e, f, &first) == doubled_product_test(e, f, &second))));
        // ... and the first-summand trace separates them
        req!(doubled_first_summand(&first) != doubled_first_summand(&second));
    }
    // control: on the ordinary carrier the same product tests do separate distinct states
    req!(rank_exact(&coords_of(&states)?) == 16);
    let (rho0, rho1) = (&states[0], &states[5]);
    req!(rho0 != rho1);
    req!(loc.iter().any(|e| loc.iter().any(|f| pairing(&kron(e, f), rho0) != pairing(&kron(e, f), rho1))));
    Ok(obj(vec![
        ("product_tests", J::from(loc.len() * loc.len())),
        ("hidden_pairs", J::from(states.len())),
        ("ordinary_product_test_rank", J::Int(16)),
        ("first_summand_traces", J::Arr(vec![s("1"), s("0")])),
    ]))
}

// ---------------------------------------------------------------- 9. tiles

pub type Factor = ([i64; 3], [i64; 3]);

pub const TILES: [Factor; 5] =
    [([1, 0, 0], [1, -1, 0]), ([1, -1, 0], [0, 0, 1]), ([0, 0, 1], [0, 1, -1]), ([0, 1, -1], [1, 0, 0]), ([1, 1, 1], [1, 1, 1])];

fn rank3(rows: &[[i64; 3]]) -> bool {
    !rows.is_empty() && rank_exact(&rows.iter().map(|r| r.iter().map(|&x| qi(x)).collect()).collect::<Mat>()) == 3
}

fn null_vector(rows: &[[i64; 3]]) -> Res<[i64; 3]> {
    for a in -2..3 {
        for b in -2..3 {
            for c in -2..3 {
                let cand = [a, b, c];
                if cand != [0, 0, 0] && rows.iter().all(|r| r.iter().zip(&cand).map(|(x, y)| x * y).sum::<i64>() == 0) {
                    return Ok(cand);
                }
            }
        }
    }
    refuse("no small null vector")
}

/// An unextendible product basis check for real product vectors in Q^3 (x) Q^3: pairwise
/// orthogonal, and for every split of the set into two parts one part's first factors or the
/// other part's second factors span Q^3 (so no product vector is orthogonal to all).
/// Returns the product vectors and the number of splits examined.
pub fn verify_upb(factors: &[Factor]) -> Res<(Vec<Vec<i64>>, usize)> {
    let vecs: Vec<Vec<i64>> = factors.iter().map(|(a, b)| a.iter().flat_map(|x| b.iter().map(move |y| x * y)).collect()).collect();
    for i in 0..vecs.len() {
        for j in i + 1..vecs.len() {
            if vecs[i].iter().zip(&vecs[j]).map(|(x, y)| x * y).sum::<i64>() != 0 {
                return refuse(format!("product vectors {i} and {j} are not orthogonal"));
            }
        }
    }
    let k = factors.len();
    for mask in 0u32..(1 << k) {
        let side_a: Vec<[i64; 3]> = (0..k).filter(|t| mask >> t & 1 == 1).map(|t| factors[t].0).collect();
        let side_b: Vec<[i64; 3]> = (0..k).filter(|t| mask >> t & 1 == 0).map(|t| factors[t].1).collect();
        if !(rank3(&side_a) || rank3(&side_b)) {
            // an orthogonal product vector exists: a orthogonal to side_a, b to side_b
            let (a, b) = (null_vector(&side_a)?, null_vector(&side_b)?);
            return refuse(format!("extendible: product vector {a:?} (x) {b:?} is orthogonal to all"));
        }
    }
    Ok((vecs, 1 << k))
}

pub fn case_tiles() -> Res<J> {
    let (vecs, covers) = verify_upb(&TILES)?;
    let norms: Vec<i64> = vecs.iter().map(|v| v.iter().map(|x| x * x).sum()).collect();
    let rho: Mat = (0..9)
        .map(|i| {
            (0..9)
                .map(|j| {
                    let sum = vecs.iter().zip(&norms).fold(Q::zero(), |acc, (v, n)| acc + qr(v[i] * v[j], *n));
                    (qi((i == j) as i64) - sum) / qi(4)
                })
                .collect()
        })
        .collect();
    req!((0..9).fold(Q::zero(), |acc, i| acc + &rho[i][i]).is_one());
    let four_sq: Mat = rmul(&rho, &rho).iter().map(|r| r.iter().map(|x| x * qi(4)).collect()).collect();
    req!(four_sq == rho);
    req!((0..9).all(|i| (0..9).all(|j| rho[i][j] == rho[j][i])));
    let pt: Mat = (0..9).map(|i| (0..9).map(|j| rho[3 * (j / 3) + i % 3][3 * (i / 3) + j % 3].clone()).collect()).collect();
    req!(pt == rho);
    let g: Mat = rho.iter().map(|r| r.iter().map(|x| x * qi(2)).collect()).collect();
    let gt: Mat = (0..9).map(|i| (0..9).map(|j| g[j][i].clone()).collect()).collect();
    req!(rmul(&gt, &g) == rho);
    req!(rank_exact(&rho) == 4);
    for v in &vecs {
        req!((0..9).all(|i| (0..9).fold(Q::zero(), |acc, j| acc + &rho[i][j] * qi(v[j])).is_zero()));
    }
    Ok(obj(vec![
        ("partition_covers", J::from(covers)),
        ("trace", s("1")),
        ("rank", J::Int(4)),
        ("ppt", J::Bool(true)),
        (
            "criterion",
            s("range criterion (cited, not checked): the product vectors of a separable decomposition lie in range(rho) = UPB-perp, and no product vector is orthogonal to the UPB"),
        ),
    ]))
}

// ---------------------------------------------------------------- driver

type Valid = fn() -> Res<J>;
type Refused = fn() -> Res<()>;

pub fn valid_cases() -> Vec<(&'static str, Valid)> {
    vec![
        ("valid:counts", case_counts),
        ("valid:spans", case_spans),
        ("valid:real_witness", case_real_witness),
        ("valid:fiducials", case_fiducials),
        ("valid:tomographic_basis", case_tomographic_basis),
        ("valid:gates", case_gates),
        ("valid:witness", case_witness),
        ("valid:hidden_coordinates", case_hidden),
        ("valid:tiles", case_tiles),
    ]
}

pub fn refusal_cases() -> Vec<(&'static str, Refused)> {
    fn wrong_span() -> Res<()> {
        verify_span_claim(4, (6, 28, 31, 31, 6)).map(|_| ())
    }
    fn mutated_delta() -> Res<()> {
        let mut d = rkron(&y2(), &y2());
        d[0][0] += qi(1);
        verify_real_witness(&d).map(|_| ())
    }
    fn nonunitary_shift() -> Res<()> {
        let mut c = controlled_shift(2, 2)?;
        c[0][1] = G::int(1);
        verify_unitary(&c)
    }
    fn forged_count() -> Res<()> {
        verify_count_claim(1, 4, 9)
    }
    fn extendible() -> Res<()> {
        verify_upb(&TILES[..4]).map(|_| ())
    }
    fn nonorthogonal() -> Res<()> {
        let mut f = TILES[..4].to_vec();
        f.push(([1, 1, 0], [1, 1, 1]));
        verify_upb(&f).map(|_| ())
    }
    fn negative_dimension() -> Res<()> {
        k_dim(1, -2).map(|_| ())
    }
    vec![
        ("refusal:wrong_span_tuple", wrong_span),
        ("refusal:mutated_delta", mutated_delta),
        ("refusal:nonunitary_shift", nonunitary_shift),
        ("refusal:forged_count", forged_count),
        ("refusal:extendible_product_set", extendible),
        ("refusal:nonorthogonal_tiles", nonorthogonal),
        ("refusal:negative_dimension", negative_dimension),
    ]
}

/// Runs the valid cases with `gates` in place of the gate case (the others unchanged).
pub fn run_cases_with_gates(gates: Valid) -> Vec<CaseRow> {
    let mut out = Vec::new();
    for (name, f) in valid_cases() {
        let f = if name == "valid:gates" { gates } else { f };
        let (detail, ok) = match f() {
            Ok(d) => (d, true),
            // a valid control that fails is a failure
            Err(e) => (s(format!("valid control failed: {}: {}", e.kind(), e.message())), false),
        };
        out.push(CaseRow { case: name.to_string(), expect_accept: true, code: None, ok, detail });
    }
    for (name, f) in refusal_cases() {
        let (detail, ok) = match f() {
            Ok(()) => ("NOT refused".to_string(), false),
            Err(Fail::Refusal(m)) => (format!("refused: {m}"), true),
            // a wrong failure type is not a refusal
            Err(e) => (format!("crashed instead of refusing: {}: {}", e.kind(), e.message()), false),
        };
        out.push(CaseRow { case: name.to_string(), expect_accept: false, code: None, ok, detail: s(detail) });
    }
    out
}

pub fn run_cases() -> Vec<CaseRow> {
    run_cases_with_gates(case_gates)
}
