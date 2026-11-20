//! Finite variety of N points on a line, computed exactly.
//!
//! Source: L. Smolin, "Quantum mechanics and the principle of maximal variety",
//! arXiv:1506.02938 v1 (9 Jun 2015), read from a text extraction of the PDF;
//! not checked against the published version. Equation numbers are those of
//! arXiv:1506.02938v1. Only the one-dimensional case (d = 1) is treated. Every
//! number here is a `BigRational`; no floating point is used anywhere.
//!
//! Everything the paper leaves open is an explicit reading in this crate:
//!
//! * [`KReading`] (admission S-K): which values of k enter the inner sum of
//!   eq. (9);
//! * [`ThetaAtR`] and [`Cutoff`] (admission S-CUT): the value of the cutoff
//!   function at a distance exactly R, and R = infinity;
//! * coincident points are refused ([`VarietyError::Coincident`]).
//!
//! The quantity returned is V/A: the normalisation constant A of eq. (9) is
//! not given in the source and is kept as a separate factor (admission S-A).
//!
//! Public entry points take validated types ([`Config`], [`Cutoff`]) and
//! return `Result`; every refusal is a [`VarietyError`] variant with a negative
//! test. The library code has no `unwrap` or `expect`; that no public function
//! can panic is argued in the bounds comments, not proved.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

// Test-only mutation switch (see the `tests` module); in a normal build every
// `mutant!` is the constant `false`.
#[cfg(test)]
macro_rules! mutant {
    ($v:ident) => {
        crate::mutants::active(crate::mutants::Mutant::$v)
    };
}
#[cfg(not(test))]
macro_rules! mutant {
    ($v:ident) => {
        false
    };
}

/// Largest number of points a [`Config`] may have.
pub const MAX_POINTS: usize = 4096;

/// Errors of the exact variety computation. Every variant is produced by a
/// public function and has a negative test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VarietyError {
    /// No points were given (eq. (9) divides by N).
    Empty,
    /// More than [`MAX_POINTS`] points.
    TooMany { got: usize },
    /// Two different labels carry the same coordinate; the view of eq. (6) is
    /// undefined there and the code refuses rather than guesses.
    Coincident { first: usize, second: usize },
    /// `view` was called with two equal coordinates.
    EqualArguments,
    /// A finite cutoff R must be positive.
    NonPositiveCutoff,
    /// A rational was requested with denominator 0.
    ZeroDenominator,
    /// A function for exactly `expected` points got `got` points.
    WrongCount { expected: usize, got: usize },
}

/// A non-empty list of at most [`MAX_POINTS`] pairwise distinct rational
/// coordinates. It cannot be built any other way.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config(Vec<BigRational>);

impl Config {
    /// Validate and wrap the coordinates (sorting and comparing neighbours).
    pub fn new(points: Vec<BigRational>) -> Result<Config, VarietyError> {
        if points.is_empty() {
            return Err(VarietyError::Empty);
        }
        if points.len() > MAX_POINTS {
            return Err(VarietyError::TooMany { got: points.len() });
        }
        let mut idx: Vec<usize> = (0..points.len()).collect();
        // Bounds: every index in `idx` is below points.len().
        idx.sort_by(|&a, &b| points[a].cmp(&points[b]));
        for w in idx.windows(2) {
            if points[w[0]] == points[w[1]] {
                let (a, b) = if w[0] < w[1] { (w[0], w[1]) } else { (w[1], w[0]) };
                return Err(VarietyError::Coincident { first: a, second: b });
            }
        }
        Ok(Config(points))
    }
    /// The coordinates.
    pub fn points(&self) -> &[BigRational] {
        &self.0
    }
    /// Number of points N (at least 1).
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// Always false (a `Config` is non-empty); provided for the usual pairing with `len`.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// Admission S-K. How the k = i and k = j terms of the inner sum of eq. (9)
/// are handled. Eq. (9) (v1) does not say; eq. (12) excludes k = i and k = j.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KReading {
    /// K1: skip k = i and k = j (as eq. (12) does).
    K1,
    /// K2: keep those k, drop only the undefined view (V^i_i or V^j_j) from
    /// the squared difference, i.e. a missing view is absent.
    K2,
    /// K3: keep all k and set the undefined view to 0.
    K3,
}

/// Admission S-CUT. The value of the cutoff function (Theta in eq. (6)) at a
/// distance exactly R. The source does not define Theta.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ThetaAtR {
    /// C0: Theta(0) = 0, a view at distance exactly R is cut off.
    C0,
    /// C1: Theta(0) = 1, a view at distance exactly R is kept.
    C1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CutoffKind {
    Infinite,
    Finite { r: BigRational, theta_at_r: ThetaAtR },
}

/// The infrared cutoff R of eq. (6). Fields are private: a finite cutoff with
/// R <= 0 cannot be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cutoff(CutoffKind);

impl Cutoff {
    /// R = infinity: no cutoff (eq. (2)).
    pub fn infinite() -> Cutoff {
        Cutoff(CutoffKind::Infinite)
    }
    /// Finite R > 0 with the declared value of Theta at distance R.
    pub fn finite(r: BigRational, theta_at_r: ThetaAtR) -> Result<Cutoff, VarietyError> {
        if r.is_positive() {
            Ok(Cutoff(CutoffKind::Finite { r, theta_at_r }))
        } else {
            Err(VarietyError::NonPositiveCutoff)
        }
    }
    /// R if finite.
    pub fn radius(&self) -> Option<&BigRational> {
        match &self.0 {
            CutoffKind::Infinite => None,
            CutoffKind::Finite { r, .. } => Some(r),
        }
    }
    /// The value of Theta at distance R if the cutoff is finite.
    pub fn theta_at_r(&self) -> Option<ThetaAtR> {
        match &self.0 {
            CutoffKind::Infinite => None,
            CutoffKind::Finite { theta_at_r, .. } => Some(*theta_at_r),
        }
    }
}

/// One complete reading of the open choices.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reading {
    pub k: KReading,
    pub cutoff: Cutoff,
}

impl Reading {
    /// Name used in printed tables, e.g. `K1/C0/R=1/2` or `K3/R=inf`.
    pub fn name(&self) -> String {
        let k = match self.k {
            KReading::K1 => "K1",
            KReading::K2 => "K2",
            KReading::K3 => "K3",
        };
        match (self.cutoff.radius(), self.cutoff.theta_at_r()) {
            (Some(r), Some(ThetaAtR::C0)) => format!("{k}/C0/R={r}"),
            (Some(r), _) => format!("{k}/C1/R={r}"),
            _ => format!("{k}/R=inf"),
        }
    }
}

/// Integer-valued rational.
pub fn int(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// Rational p/q; refuses q = 0.
pub fn rat(p: i64, q: i64) -> Result<BigRational, VarietyError> {
    if q == 0 {
        return Err(VarietyError::ZeroDenominator);
    }
    Ok(BigRational::new(BigInt::from(p), BigInt::from(q)))
}

/// Rational from literals whose denominator is a nonzero constant at every
/// call site in this file (bounds argument: no call passes q = 0).
fn lit(p: i64, q: i64) -> BigRational {
    BigRational::new(BigInt::from(p), BigInt::from(if q == 0 { 1 } else { q }))
}

fn sq(x: &BigRational) -> BigRational {
    x * x
}

fn zero() -> BigRational {
    BigRational::zero()
}

/// Whether a view at distance `d > 0` survives the cutoff (eq. (6), with the
/// declared reading of Theta at d = R).
fn survives(d: &BigRational, cutoff: &Cutoff) -> bool {
    let kept = match (cutoff.radius(), cutoff.theta_at_r()) {
        (Some(r), Some(theta)) => {
            let below = if mutant!(CutLe) { d <= r } else { d < r };
            let at = matches!(theta, ThetaAtR::C1) != mutant!(ThetaSwapped);
            below || (d == r && at)
        }
        _ => true,
    };
    kept != mutant!(CutReversed)
}

/// The view V^k_i of eq. (6) in d = 1, called as `view(x_i, x_k, cutoff)`:
/// 1/(x_i - x_k) if |x_i - x_k| is below R (or equals R and Theta(0) = 1), else
/// 0. Eq. (2) and eq. (6), v1; in d = 1, (x_i - x_k)/|x_i - x_k|^2 = 1/(x_i - x_k).
/// Equal coordinates are refused.
pub fn view(xi: &BigRational, xk: &BigRational, cutoff: &Cutoff) -> Result<BigRational, VarietyError> {
    let diff = xi - xk;
    if diff.is_zero() {
        return Err(VarietyError::EqualArguments);
    }
    if !survives(&diff.abs(), cutoff) {
        return Ok(zero());
    }
    let v = BigRational::one() / diff;
    Ok(if mutant!(ViewSign) { -v } else { v })
}

/// Table of views: `m[k][i]` is `Some(V^k_i)` for i != k and `None` for i == k
/// (the view of a system from itself is never defined in eq. (6)).
fn view_table(config: &Config, cutoff: &Cutoff) -> Result<Vec<Vec<Option<BigRational>>>, VarietyError> {
    let p = config.points();
    let mut table = Vec::with_capacity(p.len());
    for (k, xk) in p.iter().enumerate() {
        let mut row = Vec::with_capacity(p.len());
        for (i, xi) in p.iter().enumerate() {
            row.push(if i == k { None } else { Some(view(xi, xk, cutoff)?) });
        }
        table.push(row);
    }
    Ok(table)
}

fn sq_term(x: &BigRational) -> BigRational {
    if mutant!(MissingSquare) {
        x.clone()
    } else {
        sq(x)
    }
}

fn n_cubed(n: usize) -> BigRational {
    let e = if mutant!(N2NotN3) { 2 } else { 3 };
    BigRational::from_integer(BigInt::from(n).pow(e))
}

/// One term |V^k_i - V^k_j|^2 of the triple sum under reading `kr`, or `None`
/// if the reading skips this k.
fn triple_term(
    kr: KReading,
    k_is_i: bool,
    k_is_j: bool,
    a: &Option<BigRational>,
    b: &Option<BigRational>,
) -> Option<BigRational> {
    let z = zero();
    match kr {
        KReading::K1 => {
            let skip = if mutant!(K1SkipsOnlyI) { k_is_i } else { k_is_i || k_is_j };
            if skip {
                return None;
            }
            Some(sq_term(&(a.as_ref().unwrap_or(&z) - b.as_ref().unwrap_or(&z))))
        }
        KReading::K2 => Some(match (a, b) {
            (Some(a), Some(b)) => sq_term(&(a - b)),
            (Some(a), None) => sq_term(a),
            (None, Some(b)) => sq_term(b),
            (None, None) => zero(),
        }),
        KReading::K3 => Some(sq_term(&(a.as_ref().unwrap_or(&z) - b.as_ref().unwrap_or(&z)))),
    }
}

/// V/A by the direct triple sum of eq. (9) (v1):
/// V = (A/N^3) sum_{i != j} sum_k |V^k_i - V^k_j|^2, with the range of k and
/// the treatment of the undefined views set by `reading.k`. Returns V/A.
pub fn variety(config: &Config, reading: &Reading) -> Result<BigRational, VarietyError> {
    let n = config.len();
    let t = view_table(config, &reading.cutoff)?;
    let mut total = zero();
    // Bounds: i, j, k all range over 0..n and `t` is n by n.
    for i in 0..n {
        for j in 0..n {
            if i == j {
                continue;
            }
            for k in 0..n {
                if let Some(term) = triple_term(reading.k, k == i, k == j, &t[k][i], &t[k][j]) {
                    total += term;
                }
            }
        }
    }
    Ok(total / n_cubed(n))
}

/// V/A under K1, K2 and K3 in one O(N^2) pass, returned as `[K1, K2, K3]`.
/// For fixed k let a_i = V^k_i. Then the sum over ordered i != j of
/// (a_i - a_j)^2 is 2 (m sum a^2 - (sum a)^2) over a set of m members. K1
/// uses the m = N - 1 members i != k; K3 uses all N members with a_k = 0; K2
/// is K1 plus the k = i and k = j terms, each the sum over the other index of
/// a^2, added as 2 sum a^2. Equality with [`variety`] is tested (every N <= 64,
/// see the tests); it is not assumed.
pub fn variety_fast_all(config: &Config, cutoff: &Cutoff) -> Result<[BigRational; 3], VarietyError> {
    let p = config.points();
    let n = p.len();
    let (mut t1, mut t2, mut t3) = (zero(), zero(), zero());
    let two = int(2);
    let m = |c: usize| BigRational::from_integer(BigInt::from(c));
    for (k, xk) in p.iter().enumerate() {
        let mut s1 = zero();
        let mut s2 = zero();
        for (i, xi) in p.iter().enumerate() {
            if i != k {
                let a = view(xi, xk, cutoff)?;
                s2 += sq(&a);
                s1 += a;
            }
        }
        let m1 = if mutant!(FastK1OffByOne) { n } else { n - 1 };
        let m3 = if mutant!(FastK3NMinus1) { n - 1 } else { n };
        let k1 = &two * (m(m1) * &s2 - sq(&s1));
        let extra = if mutant!(FastK2NoExtra) { zero() } else { &two * &s2 };
        t2 += &k1 + extra;
        t3 += &two * (m(m3) * &s2 - sq(&s1));
        t1 += k1;
    }
    let n3 = n_cubed(n);
    Ok([t1 / &n3, t2 / &n3, t3 / n3])
}

/// V/A for one reading by the O(N^2) rearrangement ([`variety_fast_all`]).
pub fn variety_fast(config: &Config, reading: &Reading) -> Result<BigRational, VarietyError> {
    let all = variety_fast_all(config, &reading.cutoff)?;
    let [k1, k2, k3] = all;
    Ok(match reading.k {
        KReading::K1 => k1,
        KReading::K2 => k2,
        KReading::K3 => k3,
    })
}

fn three(x: &Config) -> Result<&[BigRational; 3], VarietyError> {
    <&[BigRational; 3]>::try_from(x.points()).map_err(|_| VarietyError::WrongCount { expected: 3, got: x.len() })
}

/// Closed form for N = 3, d = 1, R = infinity, reading K1 (derived by hand,
/// checked against the triple sum in the tests). With p = x_1 - x_2,
/// q = x_1 - x_3, r = x_2 - x_3:
/// V/A = (2/27) (p^4 + q^4 + r^4)/(p q r)^2.
/// Because p, q, r are signed differences with a vanishing signed sum,
/// p^4 + q^4 + r^4 = 2 (p^2 q^2 + q^2 r^2 + r^2 p^2) and so
/// V/A = (4/27) (1/p^2 + 1/q^2 + 1/r^2): a sum of two-point terms.
pub fn n3_k1_infinite_closed_form(x: &Config) -> Result<BigRational, VarietyError> {
    let [x1, x2, x3] = three(x)?;
    let p = x1 - x2;
    let q = x1 - x3;
    let r = x2 - x3;
    let num = p.pow(4) + q.pow(4) + r.pow(4);
    let den = sq(&(&p * &q * &r));
    Ok(lit(2, 27) * num / den) // den is nonzero: the three points are distinct
}

/// The same value written as a sum over the three pairs, (4/27) sum 1/D^2.
pub fn n3_k1_infinite_pair_form(x: &Config) -> Result<BigRational, VarietyError> {
    let [x1, x2, x3] = three(x)?;
    let mut s = zero();
    for (a, b) in [(x1, x2), (x1, x3), (x2, x3)] {
        // a != b: the points of a Config are distinct, so the square is nonzero.
        s += BigRational::one() / sq(&(a - b));
    }
    Ok(lit(4, 27) * s)
}

/// Eq. (56) of the source as transcribed (N = 3, d = 1), up to the prefactor
/// hbar^2/(8m): {1/D(3,2) - 1/D(2,1)^2 + 1/D(1,3) - 1/D(3,2)^2 + 1/D(2,1)
/// - 1/D(1,3)^2}, with D(i,k) = |x_i - x_k|. The extraction places the
/// exponents ambiguously; three readings are provided.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Eq56Reading {
    /// E-A: literally as transcribed (mixed first and second powers).
    Literal,
    /// E-B: every term squared, signs as printed.
    AllSquaredPrintedSigns,
    /// E-C: every term squared and every sign plus (the only one of the
    /// three that can match the N = 3 variety up to a constant).
    AllSquaredAllPlus,
}

/// Value of the braces of eq. (56) under a reading (see [`Eq56Reading`]).
pub fn eq56_braces(x: &Config, reading: Eq56Reading) -> Result<BigRational, VarietyError> {
    let [x1, x2, x3] = three(x)?;
    let (d32, d21, d13) = ((x3 - x2).abs(), (x2 - x1).abs(), (x1 - x3).abs());
    // The distances are positive because the points of a Config are distinct.
    let inv = |v: &BigRational| BigRational::one() / v;
    let inv2 = |v: &BigRational| BigRational::one() / sq(v);
    Ok(match reading {
        Eq56Reading::Literal => {
            let first = inv(&d32);
            let first = if mutant!(EaSign) { -first } else { first };
            first - inv2(&d21) + inv(&d13) - inv2(&d32) + inv(&d21) - inv2(&d13)
        }
        Eq56Reading::AllSquaredPrintedSigns => {
            inv2(&d32) - inv2(&d21) + inv2(&d13) - inv2(&d32) + inv2(&d21) - inv2(&d13)
        }
        Eq56Reading::AllSquaredAllPlus => {
            inv2(&d32) + inv2(&d21) + inv2(&d13) + inv2(&d32) + inv2(&d21) + inv2(&d13)
        }
    })
}

/// V/A for F0 (x_k = k/N), reading K1, R = infinity, in closed form:
/// 4(N-2)/N * sum_{m=1}^{N-1} (N-m)/m^2. Hand derivation: by the pair identity
/// (see the tests) V/A = 4(N-2)/N^3 sum_{i<j} 1/D_ij^2, and F0 has N-m pairs at
/// distance m/N. Tested equal to the triple sum.
pub fn f0_k1_infinite_closed_form(n: usize) -> Result<BigRational, VarietyError> {
    if n == 0 {
        return Err(VarietyError::Empty);
    }
    if n > MAX_POINTS {
        return Err(VarietyError::TooMany { got: n });
    }
    let nn = BigInt::from(n);
    let mut sum = zero();
    for m in 1..n {
        sum += BigRational::new(&nn - BigInt::from(m), BigInt::from(m) * BigInt::from(m)); // m >= 1
    }
    Ok(BigRational::new(BigInt::from(4) * (&nn - BigInt::from(2)), nn) * sum)
}

/// The finite bound V/A >= 4(N-1)(N-2)/N for F0, K1, R = infinity, from the
/// m = 1 term of [`f0_k1_infinite_closed_form`] (all other terms are >= 0 for
/// N >= 2; for N = 1 both sides are 0). Tested over a range of N.
pub fn f0_k1_infinite_lower_bound(n: usize) -> Result<BigRational, VarietyError> {
    if n == 0 {
        return Err(VarietyError::Empty);
    }
    if n > MAX_POINTS {
        return Err(VarietyError::TooMany { got: n });
    }
    let nn = BigInt::from(n);
    Ok(BigRational::new(BigInt::from(4) * (&nn - BigInt::from(1)) * (&nn - BigInt::from(2)), nn))
}

/// Declared family F0: x_k = k/N for k = 0..N-1 (uniform on [0,1), rho = 1).
pub fn family_f0(n: usize) -> Result<Config, VarietyError> {
    if n == 0 {
        return Err(VarietyError::Empty);
    }
    if n > MAX_POINTS {
        return Err(VarietyError::TooMany { got: n });
    }
    let nn = BigInt::from(n);
    Config::new((0..n).map(|k| BigRational::new(BigInt::from(k), nn.clone())).collect())
}

/// Declared family F1: x_k = (1 + (2k+1)/(2N))^2 for k = 0..N-1, the
/// quantiles at (2k+1)/(2N) of the density rho(x) = 1/(2 sqrt x) on [1,4]
/// (the map s -> s^2 sends the uniform density on s in [1,2] to rho).
pub fn family_f1(n: usize) -> Result<Config, VarietyError> {
    if n == 0 {
        return Err(VarietyError::Empty);
    }
    if n > MAX_POINTS {
        return Err(VarietyError::TooMany { got: n });
    }
    let two_n = BigInt::from(2 * n);
    let shift = if mutant!(F1OffByOne) { 2 } else { 1 };
    Config::new(
        (0..n)
            .map(|k| {
                let s = BigRational::one() + BigRational::new(BigInt::from(2 * k + shift), two_n.clone());
                sq(&s)
            })
            .collect(),
    )
}

/// Admission S-INT. The Fisher integral of F1,
/// int_1^4 rho (rho'/rho)^2 dx with rho = x^(-1/2)/2, proved by hand:
/// rho'/rho = -1/(2x); rho (rho'/rho)^2 = x^(-5/2)/8. Substituting x = s^2
/// (dx = 2 s ds) the integrand becomes s^(-4)/4 on s in [1,2], with
/// antiderivative G(s) = -s^(-3)/12, so the value is G(2) - G(1)
/// = -1/96 + 1/12 = 7/96. The code evaluates G at 2 and 1 in exact rationals
/// (the test checks that arithmetic and the algebra of the substitution at
/// sample points; the integral itself is the hand proof).
pub fn fisher_integral_f1() -> BigRational {
    let g = |s: i64| -lit(1, 12) / int(s).pow(3);
    g(2) - g(1)
}

/// Fisher integral of F0 taken between the end points of its support: rho = 1 is
/// constant, rho' = 0, so the integral is 0. The jump of rho at the ends of
/// the support is not counted (admission S-BOUNDARY).
pub fn fisher_integral_f0() -> BigRational {
    if mutant!(FisherF0One) {
        BigRational::one()
    } else {
        zero()
    }
}

/// Leading terms of eq. (30) in d = 1, int rho [1/R^2 - (rho'/rho)^2] dx
/// = 1/R^2 - Fisher, for a density with int rho = 1. `inv_r_sq` is 1/R^2
/// (0 for R = infinity).
pub fn continuum_leading(inv_r_sq: &BigRational, fisher: &BigRational) -> BigRational {
    if mutant!(LeadingSign) {
        fisher - inv_r_sq
    } else {
        inv_r_sq - fisher
    }
}

// ---------------------------------------------------------------------------
// Rendering of the decisions and the tables (exact fractions only).
// ---------------------------------------------------------------------------

/// Declared values of N for the table.
pub const DECLARED_NS: [usize; 7] = [8, 16, 32, 64, 128, 256, 512];

macro_rules! ln {
    ($o:expr, $($a:tt)*) => {{
        $o.push_str(&format!($($a)*));
        $o.push('\n');
    }};
}

const KS: [(KReading, &str); 3] = [(KReading::K1, "K1"), (KReading::K2, "K2"), (KReading::K3, "K3")];

fn k_phrase(kn: &str) -> &'static str {
    match kn {
        "K1" => "K1 (the k-range of eq. 12)",
        "K2" => "K2 (keeps k = i, j)",
        _ => "K3 (keeps k = i, j)",
    }
}

fn all_true(bs: &[bool]) -> bool {
    bs.iter().all(|b| *b)
}

/// Whether `v` equals both the closed form and the pair form of N = 3,
/// K1, R = infinity on `cfg`.
fn n3_forms_agree(cfg: &Config, v: &BigRational) -> Result<bool, VarietyError> {
    Ok(*v == n3_k1_infinite_closed_form(cfg)? && *v == n3_k1_infinite_pair_form(cfg)?)
}

fn holds(b: bool) -> &'static str {
    if b {
        "holds under"
    } else {
        "does not hold under"
    }
}

fn yes(b: bool) -> &'static str {
    if b {
        "yes"
    } else {
        "no"
    }
}

fn v_of(c: &Config, k: KReading, cut: &Cutoff) -> Result<BigRational, VarietyError> {
    variety(c, &Reading { k, cutoff: cut.clone() })
}

fn join(vals: &[BigRational]) -> String {
    vals.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
}

fn decision_cutoffs() -> Result<[(&'static str, Cutoff); 3], VarietyError> {
    Ok([
        ("R=inf", Cutoff::infinite()),
        ("R=1/C0", Cutoff::finite(int(1), ThetaAtR::C0)?),
        ("R=1/C1", Cutoff::finite(int(1), ThetaAtR::C1)?),
    ])
}

fn decisions_n1(out: &mut String, cuts: &[(&'static str, Cutoff)]) -> Result<(), VarietyError> {
    let one = Config::new(vec![int(5)])?;
    ln!(out, "-- N=1: V/A on x={{5}}");
    let mut all_zero = true;
    for (k, kn) in KS {
        for (cn, c) in cuts {
            let v = v_of(&one, k, c)?;
            all_zero &= v.is_zero();
            ln!(out, "  {kn}/{cn}: {v}");
        }
    }
    ln!(out, "  source sentence: \"for such systems there is no confusion possible and no quantum potential\"");
    ln!(out, "  V/A = 0 in all printed settings: {}", yes(all_zero));
    Ok(())
}

fn decisions_n2(out: &mut String, cuts: &[(&'static str, Cutoff)]) -> Result<(), VarietyError> {
    ln!(out, "-- N=2: V/A on x={{0,D}} for D in 1/4, 1/2, 1, 2, 3");
    let ds = [lit(1, 4), lit(1, 2), int(1), int(2), int(3)];
    let mut rows: Vec<(&str, &str, bool)> = Vec::new();
    let mut two_point_checks: Vec<bool> = Vec::new();
    for (k, kn) in KS {
        for (cn, c) in cuts {
            let mut vals = Vec::new();
            for d in &ds {
                let v = v_of(&Config::new(vec![int(0), d.clone()])?, k, c)?;
                if k != KReading::K1 && cn == &"R=inf" {
                    two_point_checks.push(v == BigRational::one() / (int(2) * sq(d)));
                }
                vals.push(v);
            }
            let zero_row = vals.iter().all(|x| x.is_zero());
            ln!(out, "  {kn}/{cn}: [{}]  V/A is zero at every printed D: {}", join(&vals), yes(zero_row));
            rows.push((kn, *cn, zero_row));
        }
    }
    ln!(out, "  source sentence: \"A single pair would have no quantum potential, as that is a three body interaction.\"");
    ln!(out, "  reading the sentence as V/A = 0 at every printed D:");
    for (kn, cn, z) in rows {
        ln!(out, "    {} {} at {cn}", holds(z), k_phrase(kn));
    }
    ln!(out, "  R=inf rows of K2 and K3 equal 1/(2 D^2) at every printed D: {}", yes(all_true(&two_point_checks)));
    Ok(())
}

fn decisions_n3(out: &mut String, cuts: &[(&'static str, Cutoff)]) -> Result<(), VarietyError> {
    ln!(out, "-- N=3: V/A on x={{0,a,b}}");
    let grid = [
        (int(1), int(3)),
        (int(1), int(2)),
        (int(2), int(6)),
        (int(1), int(4)),
        (int(3), int(4)),
        (lit(1, 2), int(1)),
    ];
    ln!(out, "  grid (a,b): 1,3 | 1,2 | 2,6 | 1,4 | 3,4 | 1/2,1");
    let mut constant_rows: Vec<String> = Vec::new();
    let mut count = 0usize;
    let mut forms_checks: Vec<bool> = Vec::new();
    for (k, kn) in KS {
        for (cn, c) in cuts {
            let mut vals = Vec::new();
            for (a, b) in &grid {
                let cfg = Config::new(vec![int(0), a.clone(), b.clone()])?;
                vals.push(v_of(&cfg, k, c)?);
                if k == KReading::K1 && cn == &"R=inf" {
                    let last = vals.last().cloned().unwrap_or_else(zero);
                    forms_checks.push(n3_forms_agree(&cfg, &last)?);
                }
            }
            let nonconst = vals.first().is_some_and(|f| vals.iter().any(|x| x != f));
            count += usize::from(nonconst);
            if !nonconst {
                constant_rows.push(format!("{kn}/{cn}"));
            }
            ln!(out, "  {kn}/{cn}: [{}]  V/A varies on the grid: {}", join(&vals), yes(nonconst));
        }
    }
    ln!(out, "  source sentence: \"At this point the quantum potential enters.\"");
    ln!(out, "  V/A varies on the printed grid in {count} of 9 settings; constant on the grid in: [{}]", constant_rows.join(", "));
    ln!(out, "  K1, R=inf rows equal the closed form (2/27)(p^4+q^4+r^4)/(pqr)^2 and the pair form (4/27) sum 1/D^2: {}", yes(all_true(&forms_checks)));
    ln!(out, "  hand identity for R=inf, d=1 (tested N=2..14): K1 = 4(N-2)/N^3 sum_{{i<j}} 1/D_ij^2, K2 = K3 = 4(N-1)/N^3 sum_{{i<j}} 1/D_ij^2");
    ln!(out, "  whether the varying term is Bohm's quantum potential is not decided here (eq. 31 is a limit statement)");
    Ok(())
}

fn decisions_eq56(out: &mut String) -> Result<(), VarietyError> {
    ln!(out, "-- eq. (56) braces next to V/A (K1, R=inf)");
    let inf = Cutoff::infinite();
    for pts in [[0, 1, 3], [0, 2, 6]] {
        let x = Config::new(pts.iter().map(|&p| int(p)).collect())?;
        ln!(out, "  x={{{},{},{}}}: V/A = {} ; E-A literal = {} ; E-B all squared, printed signs = {} ; E-C all squared, all plus = {}",
            pts[0], pts[1], pts[2],
            v_of(&x, KReading::K1, &inf)?,
            eq56_braces(&x, Eq56Reading::Literal)?,
            eq56_braces(&x, Eq56Reading::AllSquaredPrintedSigns)?,
            eq56_braces(&x, Eq56Reading::AllSquaredAllPlus)?);
        let c = eq56_braces(&x, Eq56Reading::AllSquaredAllPlus)?;
        ln!(out, "    V/A = (2/27) E-C: {}", yes(v_of(&x, KReading::K1, &inf)? == lit(2, 27) * c));
    }
    Ok(())
}

fn decisions_text() -> Result<String, VarietyError> {
    let mut out = String::new();
    ln!(out, "== DECISIONS (V/A, exact; D = distance) ==");
    ln!(out, "cutoff settings used: R=inf; R=1 with Theta(0)=0 (C0); R=1 with Theta(0)=1 (C1)");
    let cuts = decision_cutoffs()?;
    decisions_n1(&mut out, &cuts)?;
    decisions_n2(&mut out, &cuts)?;
    decisions_n3(&mut out, &cuts)?;
    decisions_eq56(&mut out)?;
    Ok(out)
}

/// One printed series: its key, and for each listed N the pair (V/A, gap).
type SeriesRows = Vec<(String, BigRational, BigRational)>;

/// A cutoff of the table: display label, series tag, cutoff.
type TableCut = (String, String, Cutoff);

fn rows_for(
    out: &mut String,
    name: &str,
    cfg: &Config,
    cuts: &[TableCut],
    inv_r_sq: &BigRational,
    fisher: &BigRational,
) -> Result<SeriesRows, VarietyError> {
    let lead = continuum_leading(inv_r_sq, fisher);
    ln!(out, "  family {name}: eq.(30) leading terms (1/R^2 - Fisher) = {lead}");
    let mut rows = Vec::new();
    for (label, tag, cut) in cuts {
        let all = variety_fast_all(cfg, cut)?;
        for ((_, kn), v) in KS.iter().zip(all.iter()) {
            let gap = v - &lead;
            ln!(out, "    {kn}/{label}: V/A = {v} ; gap V/A - leading = {gap}");
            rows.push((format!("{name}/{kn}/{tag}"), v.clone(), gap));
        }
    }
    Ok(rows)
}

/// Compare two evaluators of V/A on the declared families at N = 8, 16, 32
/// for all three K readings (R = 3/N, C1). `Ok(false)` on any difference.
fn cross_check_with<F, G>(f: F, g: G) -> Result<bool, VarietyError>
where
    F: Fn(&Config, &Reading) -> Result<BigRational, VarietyError>,
    G: Fn(&Config, &Reading) -> Result<BigRational, VarietyError>,
{
    let mut agree = Vec::new();
    for n in [8usize, 16, 32] {
        for cfg in [family_f0(n)?, family_f1(n)?] {
            for (k, _) in KS {
                let cut = Cutoff::finite(BigRational::new(BigInt::from(3), BigInt::from(n)), ThetaAtR::C1)?;
                let r = Reading { k, cutoff: cut };
                agree.push(f(&cfg, &r)? == g(&cfg, &r)?);
            }
        }
    }
    Ok(all_true(&agree))
}

fn cross_check(out: &mut String) -> Result<(), VarietyError> {
    if cross_check_with(variety, variety_fast)? {
        ln!(out, "triple-sum value equals fast value for F0, F1 at N = 8, 16, 32, all three K readings, R = 3/N, C1 (computed in this run)");
    } else {
        ln!(out, "cross-check FAILED");
    }
    Ok(())
}

fn n_block(
    out: &mut String,
    n: usize,
    r_prime: &BigRational,
    fixed: [&BigRational; 2],
) -> Result<SeriesRows, VarietyError> {
    ln!(out, "");
    ln!(out, "-- N = {n}");
    // n >= 1 here: render_table refuses N = 0 before any arithmetic.
    let r_n = r_prime / BigRational::from_integer(BigInt::from(n));
    let fams = [("F0", family_f0(n)?, fisher_integral_f0()), ("F1", family_f1(n)?, fisher_integral_f1())];
    let mut rows = Vec::new();
    for ((name, cfg, fisher), fixed_r) in fams.iter().zip(fixed) {
        let a = [
            (format!("R={r_n},C0"), "a/C0".to_string(), Cutoff::finite(r_n.clone(), ThetaAtR::C0)?),
            (format!("R={r_n},C1"), "a/C1".to_string(), Cutoff::finite(r_n.clone(), ThetaAtR::C1)?),
        ];
        let inv_a = BigRational::one() / sq(&r_n);
        ln!(out, " scaling (a) R = r'/N = {r_n}, 1/R^2 = {inv_a}");
        rows.extend(rows_for(out, name, cfg, &a, &inv_a, fisher)?);
        let b = [
            (format!("R={fixed_r},C0"), "b/C0".to_string(), Cutoff::finite(fixed_r.clone(), ThetaAtR::C0)?),
            (format!("R={fixed_r},C1"), "b/C1".to_string(), Cutoff::finite(fixed_r.clone(), ThetaAtR::C1)?),
        ];
        let inv_b = BigRational::one() / sq(fixed_r);
        ln!(out, " scaling (b) fixed R = {fixed_r}, 1/R^2 = {inv_b}");
        rows.extend(rows_for(out, name, cfg, &b, &inv_b, fisher)?);
        ln!(out, " scaling (c) R = inf, 1/R^2 = 0");
        let c = [("R=inf".to_string(), "c/inf".to_string(), Cutoff::infinite())];
        rows.extend(rows_for(out, name, cfg, &c, &zero(), fisher)?);
    }
    Ok(rows)
}

/// Facts about one series (a list of `(N, V/A, gap)` in the order listed),
/// computed from the rows only. An observation on the listed N, not a limit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeriesSummary {
    /// V/A strictly increases at every step.
    pub increasing: bool,
    /// V/A at the last N divided by V/A at the previous N (`None` if the
    /// previous value is 0).
    pub last_ratio: Option<BigRational>,
    /// The ratio lies strictly between 3/2 and 5/2.
    pub ratio_between_3_2_and_5_2: bool,
    /// |gap| at the last N exceeds |gap| at the first N.
    pub gap_abs_grows: bool,
    /// One character per N: `+`, `-` or `0` for the sign of the gap.
    pub gap_signs: String,
}

/// Summarise a series; `None` if it has fewer than two entries.
pub fn summarize(points: &[(usize, BigRational, BigRational)]) -> Option<SeriesSummary> {
    let (first, last) = (points.first()?, points.last()?);
    let prev = points.get(points.len().checked_sub(2)?)?;
    let increasing = points.windows(2).all(|w| w[0].1 < w[1].1);
    let last_ratio = if prev.1.is_zero() { None } else { Some(&last.1 / &prev.1) };
    let ratio_between_3_2_and_5_2 = last_ratio.as_ref().is_some_and(|q| *q > lit(3, 2) && *q < lit(5, 2));
    let gap_signs = points
        .iter()
        .map(|p| {
            if p.2.is_positive() {
                '+'
            } else if p.2.is_negative() {
                '-'
            } else {
                '0'
            }
        })
        .collect();
    Some(SeriesSummary {
        increasing,
        last_ratio,
        ratio_between_3_2_and_5_2,
        gap_abs_grows: last.2.abs() > first.2.abs(),
        gap_signs,
    })
}

/// Group the rows of all blocks by series key, in first-seen order.
fn group_series(blocks: Vec<(usize, SeriesRows)>) -> Vec<(String, Vec<(usize, BigRational, BigRational)>)> {
    let mut series: Vec<(String, Vec<(usize, BigRational, BigRational)>)> = Vec::new();
    for (n, rows) in blocks {
        for (key, v, gap) in rows {
            match series.iter_mut().find(|(k, _)| *k == key) {
                Some((_, pts)) => pts.push((n, v, gap)),
                None => series.push((key, vec![(n, v, gap)])),
            }
        }
    }
    series
}

fn summary_text(series: &[(String, Vec<(usize, BigRational, BigRational)>)]) -> Result<String, VarietyError> {
    let mut out = String::new();
    ln!(out, "");
    ln!(out, "== SUMMARY (computed from the rows above; an observation on the listed N only, not a limit) ==");
    let mut inc = 0usize;
    let mut total = 0usize;
    let mut growing = 0usize;
    for (key, pts) in series {
        let Some(s) = summarize(pts) else {
            ln!(out, "series {key}: fewer than two N listed");
            continue;
        };
        total += 1;
        inc += usize::from(s.increasing);
        growing += usize::from(s.gap_abs_grows);
        let ratio = s.last_ratio.as_ref().map_or("undefined (previous value 0)".to_string(), |q| q.to_string());
        ln!(out, "series {key}: V/A strictly increases at every step: {}; V_last/V_previous = {ratio}; strictly between 3/2 and 5/2: {}; |gap| at last N exceeds |gap| at first N: {}; gap signs by N: {}",
            yes(s.increasing), yes(s.ratio_between_3_2_and_5_2), yes(s.gap_abs_grows), s.gap_signs);
    }
    ln!(out, "series with V/A strictly increasing at every step: {inc} of {total}");
    ln!(out, "series with |gap| larger at the last N than at the first N: {growing} of {total}");
    if let Some((_, pts)) = series.iter().find(|(k, _)| k == "F0/K1/c/inf") {
        let mut closed = Vec::new();
        let mut bound = Vec::new();
        for (n, v, _) in pts {
            closed.push(*v == f0_k1_infinite_closed_form(*n)?);
            bound.push(*v >= f0_k1_infinite_lower_bound(*n)?);
        }
        ln!(out, "F0, K1, R=inf: V/A = 4(N-2)/N * sum_{{m=1}}^{{N-1}} (N-m)/m^2 at every listed N: {}", yes(all_true(&closed)));
        ln!(out, "F0, K1, R=inf: V/A >= 4(N-1)(N-2)/N (the m = 1 term) at every listed N: {}", yes(all_true(&bound)));
    }
    Ok(out)
}

/// The full text of the decisions and the tables for the given N, with
/// R = r'/N (`r_prime`), a fixed R for F0 and a fixed R for F1, followed by a
/// summary computed from the rows. Exact fractions only. All R values must be
/// positive and every N between 1 and [`MAX_POINTS`]; both are checked before
/// any arithmetic.
pub fn render_table(
    ns: &[usize],
    r_prime: &BigRational,
    fixed_r_f0: &BigRational,
    fixed_r_f1: &BigRational,
) -> Result<String, VarietyError> {
    for r in [r_prime, fixed_r_f0, fixed_r_f1] {
        Cutoff::finite(r.clone(), ThetaAtR::C0)?;
    }
    for &n in ns {
        if n == 0 {
            return Err(VarietyError::Empty);
        }
        if n > MAX_POINTS {
            return Err(VarietyError::TooMany { got: n });
        }
    }
    let mut out = String::new();
    ln!(out, "Smolin 2015 (arXiv:1506.02938 v1), d = 1, exact rational arithmetic; values are V/A");
    ln!(out, "readings: S-K in K1 (skip k=i,j), K2 (drop undefined view), K3 (undefined view = 0, all k); S-CUT in C0 (Theta(0)=0), C1 (Theta(0)=1), R=inf");
    ln!(out, "coincident points are refused with an error");
    out.push_str(&decisions_text()?);
    ln!(out, "");
    ln!(out, "== TABLES ==");
    ln!(out, "F0: x_k = k/N, k = 0..N-1 (rho = 1 on [0,1)); Fisher integral {} (taken between the end points of the support; the jumps of rho at the end points are not counted, S-BOUNDARY)", fisher_integral_f0());
    ln!(out, "F1: x_k = (1+(2k+1)/(2N))^2 (quantiles of rho = 1/(2 sqrt x) on [1,4]); Fisher integral = {} (S-INT)", fisher_integral_f1());
    ln!(out, "R scalings: (a) R = r'/N with r' = {r_prime}; (b) fixed R = {fixed_r_f0} for F0, fixed R = {fixed_r_f1} for F1; (c) R = inf");
    ln!(out, "eq.(30) leading terms: int rho [1/R^2 - (rho'/rho)^2] dx = 1/R^2 - Fisher");
    ln!(out, "gap = V_N/A - leading terms (a difference of two exact numbers; no claim about its size or limit)");
    ln!(out, "normalisation: eq.(30) has no A; V_N/A is compared with its bracket (S-A, S-EQ30)");
    cross_check(&mut out)?;
    let mut blocks = Vec::new();
    for &n in ns {
        blocks.push((n, n_block(&mut out, n, r_prime, [fixed_r_f0, fixed_r_f1])?));
    }
    out.push_str(&summary_text(&group_series(blocks))?);
    Ok(out)
}

/// [`render_table`] with the declared parameters: r' = 3, fixed R = 1/2 (F0)
/// and 3/2 (F1).
pub fn render_declared_table(ns: &[usize]) -> Result<String, VarietyError> {
    render_table(ns, &int(3), &lit(1, 2), &lit(3, 2))
}

#[cfg(test)]
mod mutants {
    use std::cell::Cell;

    /// Named faults injected through [`active`] by the mutation campaign.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Mutant {
        None,
        K1SkipsOnlyI,
        CutLe,
        CutReversed,
        MissingSquare,
        N2NotN3,
        ViewSign,
        ThetaSwapped,
        FastK1OffByOne,
        FastK3NMinus1,
        FastK2NoExtra,
        F1OffByOne,
        LeadingSign,
        FisherF0One,
        EaSign,
    }

    thread_local! {
        static CURRENT: Cell<Mutant> = const { Cell::new(Mutant::None) };
    }

    pub fn active(m: Mutant) -> bool {
        CURRENT.with(|c| c.get() == m)
    }

    pub fn set(m: Mutant) {
        CURRENT.with(|c| c.set(m));
    }
}

#[cfg(test)]
mod tests {
    use super::mutants::{set, Mutant};
    use super::*;

    /// Deterministic generator (xorshift64) for the tests.
    struct Xorshift(u64);
    impl Xorshift {
        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn below(&mut self, m: u64) -> u64 {
            self.next_u64() % m
        }
    }

    fn r(p: i64, q: i64) -> BigRational {
        rat(p, q).unwrap()
    }
    fn cfg(v: &[BigRational]) -> Config {
        Config::new(v.to_vec()).unwrap()
    }
    fn fin(x: BigRational, t: ThetaAtR) -> Cutoff {
        Cutoff::finite(x, t).unwrap()
    }
    fn rd(k: KReading, cutoff: Cutoff) -> Reading {
        Reading { k, cutoff }
    }
    const KR: [KReading; 3] = [KReading::K1, KReading::K2, KReading::K3];

    /// N distinct random rationals p/q (p in -60..60, q in 1..=7).
    fn random_config(rng: &mut Xorshift, n: usize) -> Config {
        let mut out: Vec<BigRational> = Vec::with_capacity(n);
        while out.len() < n {
            let c = r(rng.below(121) as i64 - 60, rng.below(7) as i64 + 1);
            if !out.contains(&c) {
                out.push(c);
            }
        }
        cfg(&out)
    }

    /// N distinct a/q with one q in 1..=3 and a in 0..(3n/2+2): short exact sums.
    fn random_config_dense(rng: &mut Xorshift, n: usize) -> Config {
        let q = rng.below(3) as i64 + 1;
        let span = (3 * n / 2 + 2) as u64;
        let mut a: Vec<i64> = Vec::new();
        while a.len() < n {
            let c = rng.below(span) as i64;
            if !a.contains(&c) {
                a.push(c);
            }
        }
        cfg(&a.into_iter().map(|v| r(v, q)).collect::<Vec<_>>())
    }

    fn var(c: &Config, k: KReading, cut: &Cutoff) -> Result<BigRational, VarietyError> {
        variety(c, &rd(k, cut.clone()))
    }

    /// The checks the mutation campaign runs: `(name, passed)`. All must pass
    /// with no mutant active. Written without panics so that a mutant cannot
    /// abort the campaign.
    fn battery() -> Vec<(&'static str, bool)> {
        let mut v: Vec<(&'static str, bool)> = Vec::new();
        let inf = Cutoff::infinite();
        let c = |x: i64, t| Cutoff::finite(int(x), t).ok();
        let half = |t| Cutoff::finite(r(1, 2), t).ok();
        let (Some(c2_0), Some(c2_1), Some(h0), Some(h1)) =
            (c(2, ThetaAtR::C0), c(2, ThetaAtR::C1), half(ThetaAtR::C0), half(ThetaAtR::C1))
        else {
            return vec![("cutoffs_constructible", false)];
        };
        v.push(("view_sign", view(&int(1), &int(0), &inf) == Ok(int(1)) && view(&int(0), &int(1), &inf) == Ok(int(-1))));
        let (Ok(x2), Ok(x3)) = (Config::new(vec![int(0), r(1, 2)]), Config::new(vec![int(0), int(1), int(3)])) else {
            return vec![("configs_constructible", false)];
        };
        v.push(("n2_hand_values", var(&x2, KReading::K1, &inf) == Ok(int(0))
            && var(&x2, KReading::K2, &inf) == Ok(int(2))
            && var(&x2, KReading::K3, &inf) == Ok(int(2))));
        v.push(("n2_tie_c0_c1", var(&x2, KReading::K3, &h0) == Ok(int(0)) && var(&x2, KReading::K3, &h1) == Ok(int(2))));
        v.push(("n3_hand_values", var(&x3, KReading::K1, &inf) == Ok(r(49, 243))
            && var(&x3, KReading::K2, &inf) == Ok(r(98, 243))
            && var(&x3, KReading::K3, &inf) == Ok(r(98, 243))));
        v.push(("n3_tie_c0_c1", var(&x3, KReading::K1, &c2_0) == Ok(r(4, 27)) && var(&x3, KReading::K1, &c2_1) == Ok(r(7, 27))));
        // exact agreement of the triple sum and the rearrangement on fixed configurations
        let pts = [0, 1, 3, 7, 12, 20, 21];
        let mut agree = true;
        for n in 1..=pts.len() {
            if let Ok(cf) = Config::new(pts[..n].iter().map(|&p| int(p)).collect()) {
                for cut in [&inf, &c2_0, &c2_1] {
                    for k in KR {
                        let reading = rd(k, cut.clone());
                        agree &= variety(&cf, &reading) == variety_fast(&cf, &reading) && variety(&cf, &reading).is_ok();
                    }
                }
            }
        }
        v.push(("triple_equals_fast", agree));
        v.push(("continuum_leading", continuum_leading(&r(4, 9), &r(7, 96)) == r(107, 288)));
        v.push(("fisher_f0_zero", fisher_integral_f0() == int(0)));
        v.push(("fisher_f1", fisher_integral_f1() == r(7, 96)));
        v.push(("eq56_literal", eq56_braces(&x3, Eq56Reading::Literal) == Ok(r(17, 36))));
        v.push(("family_f1", family_f1(2).map(|f| f.points().to_vec()).ok() == Some(vec![r(25, 16), r(49, 16)])));
        v.push(("family_f0", family_f0(4).map(|f| f.points().to_vec()).ok() == Some(vec![int(0), r(1, 4), r(1, 2), r(3, 4)])));
        v
    }

    #[test]
    fn battery_passes_without_a_mutant() {
        set(Mutant::None);
        for (name, ok) in battery() {
            assert!(ok, "check {name} failed");
        }
    }

    const MUTANTS: [(Mutant, &str, &str); 14] = [
        (Mutant::K1SkipsOnlyI, "M01", "K1 skips only k = i (keeps k = j with the view set to 0)"),
        (Mutant::CutLe, "M02", "cutoff comparison < replaced by <="),
        (Mutant::CutReversed, "M03", "cutoff reversed (views kept beyond R, cut below R)"),
        (Mutant::MissingSquare, "M04", "triple-sum term without the square"),
        (Mutant::N2NotN3, "M05", "normalisation N^3 replaced by N^2"),
        (Mutant::ViewSign, "M06", "view sign reversed (-1/(x_i - x_k))"),
        (Mutant::ThetaSwapped, "M07", "value of Theta at distance R swapped (C0 and C1)"),
        (Mutant::FastK1OffByOne, "M08", "fast K1 uses N members instead of N-1"),
        (Mutant::FastK3NMinus1, "M09", "fast K3 uses N-1 members instead of N"),
        (Mutant::FastK2NoExtra, "M10", "fast K2 omits the k = i, j terms"),
        (Mutant::F1OffByOne, "M11", "family F1 uses 2k+2 instead of 2k+1"),
        (Mutant::LeadingSign, "M12", "continuum_leading sign reversed"),
        (Mutant::FisherF0One, "M13", "fisher_integral_f0 returns 1"),
        (Mutant::EaSign, "M14", "eq. (56) E-A first term sign reversed"),
    ];

    fn receipt_text() -> String {
        let mut killed = 0usize;
        let mut survived = 0usize;
        let mut rows = String::new();
        for (m, id, name) in MUTANTS {
            set(m);
            let failing = battery().into_iter().find(|(_, ok)| !*ok).map(|(n, _)| n);
            set(Mutant::None);
            let status = if failing.is_some() { "killed" } else { "survived" };
            killed += usize::from(failing.is_some());
            survived += usize::from(failing.is_none());
            rows.push_str(&format!(
                "    {{\"id\": \"{id}\", \"name\": \"{name}\", \"status\": \"{status}\", \"first_failing_check\": \"{}\"}},\n",
                failing.unwrap_or("none")
            ));
        }
        let rows = rows.trim_end_matches(",\n").to_string();
        let den = killed + survived;
        let big_r = if den == 0 { "null".to_string() } else { format!("\"{killed}/{den}\"") };
        format!(
            "{{\n  \"date\": \"2026-11-11\",\n  \"mutants\": [\n{rows}\n  ],\n  \"killed\": {killed},\n  \"survived\": {survived},\n  \"demonstrably_equivalent\": 0,\n  \"invalid\": 0,\n  \"inconclusive\": 0,\n  \"unrun\": 0,\n  \"R\": {big_r}\n}}\n"
        )
    }

    fn evidence_path(name: &str) -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../dag/derivations/evidence/least_action/variety_fisher_engine").join(name)
    }

    #[test]
    fn mutation_campaign_matches_recorded_receipt() {
        let text = receipt_text();
        if std::env::var("TFQM_WRITE_EVIDENCE").is_ok() {
            std::fs::write(evidence_path("mutation_receipt.json"), &text).unwrap();
        }
        assert_eq!(text, include_str!("../../../../dag/derivations/evidence/least_action/variety_fisher_engine/mutation_receipt.json"));
        assert!(text.contains("\"survived\": 0"), "a mutant survived: see the receipt");
    }

    #[test]
    fn view_signs() {
        let x = cfg(&[int(0), int(1)]);
        let inf = Cutoff::infinite();
        let p = x.points();
        assert_eq!(view(&p[1], &p[0], &inf), Ok(int(1))); // V^0_1
        assert_eq!(view(&p[0], &p[1], &inf), Ok(int(-1))); // V^1_0
        assert_eq!(view(&p[0], &p[0], &inf), Err(VarietyError::EqualArguments));
    }

    #[test]
    fn n1_is_zero_in_every_reading() {
        for k in KR {
            assert_eq!(var(&cfg(&[int(5)]), k, &Cutoff::infinite()), Ok(int(0)));
            assert_eq!(variety_fast(&cfg(&[int(5)]), &rd(k, Cutoff::infinite())), Ok(int(0)));
        }
    }

    #[test]
    fn n2_hand_values() {
        // x = {0, 1/2}, d = 1/2. K1 has no k not equal to i or j: V = 0. K2/K3: two
        // ordered pairs, each with k = i and k = j giving 1/d^2 = 4: total 16,
        // divided by N^3 = 8 gives 2 = 1/(2 d^2).
        let x = cfg(&[int(0), r(1, 2)]);
        let inf = Cutoff::infinite();
        assert_eq!(var(&x, KReading::K1, &inf), Ok(int(0)));
        assert_eq!(var(&x, KReading::K2, &inf), Ok(int(2)));
        assert_eq!(var(&x, KReading::K3, &inf), Ok(int(2)));
        for k in KR {
            assert_eq!(var(&x, k, &fin(r(1, 4), ThetaAtR::C1)), Ok(int(0)));
        }
        assert_eq!(var(&x, KReading::K3, &fin(r(1, 2), ThetaAtR::C0)), Ok(int(0)));
        assert_eq!(var(&x, KReading::K3, &fin(r(1, 2), ThetaAtR::C1)), Ok(int(2)));
        assert_eq!(var(&cfg(&[int(0), int(1)]), KReading::K3, &inf), Ok(r(1, 2)));
    }

    #[test]
    fn n3_hand_values() {
        // x = {0, 1, 3}. K1, R = inf: k = 0: (1 - 1/3)^2 = 4/9; k = 1:
        // (-1 - 1/2)^2 = 9/4; k = 2: (-1/3 + 1/2)^2 = 1/36. Sum 98/36; two
        // ordered pairs per unordered: 98/18; over 27: 49/243.
        let x = cfg(&[int(0), int(1), int(3)]);
        let inf = Cutoff::infinite();
        assert_eq!(var(&x, KReading::K1, &inf), Ok(r(49, 243)));
        // K2/K3 add 2 sum_k sum_{i != k} V^2 = 4 (1 + 1/9 + 1/4) = 49/9 to 49/9: 98/9 over 27.
        assert_eq!(var(&x, KReading::K2, &inf), Ok(r(98, 243)));
        assert_eq!(var(&x, KReading::K3, &inf), Ok(r(98, 243)));
        // R = 2 (tie at the pair 1,3 whose distance is 2). K1, hand: C0: 1 + 1 + 0 = 2 -> 4/27; C1: 1 + 9/4 + 1/4 = 7/2 -> 7/27.
        assert_eq!(var(&x, KReading::K1, &fin(int(2), ThetaAtR::C0)), Ok(r(4, 27)));
        assert_eq!(var(&x, KReading::K1, &fin(int(2), ThetaAtR::C1)), Ok(r(7, 27)));
    }

    #[test]
    fn n3_closed_form_and_pair_form_match_triple_sum() {
        let mut rng = Xorshift(0x1234_5678_9abc_def1);
        for _ in 0..60 {
            let c = random_config(&mut rng, 3);
            let v = var(&c, KReading::K1, &Cutoff::infinite()).unwrap();
            assert_eq!(v, n3_k1_infinite_closed_form(&c).unwrap());
            assert_eq!(v, n3_k1_infinite_pair_form(&c).unwrap());
        }
    }

    #[test]
    fn n3_is_nonconstant_scales_and_translates() {
        let a = cfg(&[int(0), int(1), int(3)]);
        let b = cfg(&[int(0), int(2), int(6)]);
        let c = cfg(&[int(0), int(1), int(2)]);
        let inf = Cutoff::infinite();
        let (va, vb, vc) = (
            var(&a, KReading::K1, &inf).unwrap(),
            var(&b, KReading::K1, &inf).unwrap(),
            var(&c, KReading::K1, &inf).unwrap(),
        );
        assert_ne!(va, vc);
        assert_eq!(vb * int(4), va); // homogeneous of degree -2
        let t = cfg(&[r(7, 3), r(10, 3), r(16, 3)]);
        assert_eq!(var(&t, KReading::K1, &inf), var(&a, KReading::K1, &inf));
    }

    #[test]
    fn n3_with_cutoff_is_not_a_sum_of_pair_terms() {
        // R = 2, C1, x = {0,1,3}: V = 7/27; the pair form (4/27) sum f(D) with
        // f(D) = 1/D^2 if D <= 2 else 0 would give (4/27)(1 + 1/4) = 5/27.
        let x = cfg(&[int(0), int(1), int(3)]);
        let v = var(&x, KReading::K1, &fin(int(2), ThetaAtR::C1)).unwrap();
        assert_eq!(v, r(7, 27));
        assert_ne!(v, r(4, 27) * (int(1) + r(1, 4)));
    }

    #[test]
    fn readings_differ_on_one_configuration() {
        let x = cfg(&[int(0), int(1), int(3)]);
        let inf = Cutoff::infinite();
        let v1 = var(&x, KReading::K1, &inf).unwrap();
        let v2 = var(&x, KReading::K2, &inf).unwrap();
        let v3 = var(&x, KReading::K3, &inf).unwrap();
        assert_ne!(v1, v2);
        assert_eq!(v2, v3);
        let c0 = var(&x, KReading::K1, &fin(int(2), ThetaAtR::C0)).unwrap();
        let c1 = var(&x, KReading::K1, &fin(int(2), ThetaAtR::C1)).unwrap();
        assert_ne!(c0, c1);
        assert_ne!(c1, v1);
    }

    #[test]
    fn k2_equals_k3_on_random_configurations() {
        let mut rng = Xorshift(77);
        for n in 1..=9 {
            let c = random_config(&mut rng, n);
            for cut in [Cutoff::infinite(), fin(r(5, 3), ThetaAtR::C0), fin(r(5, 3), ThetaAtR::C1)] {
                assert_eq!(var(&c, KReading::K2, &cut), var(&c, KReading::K3, &cut));
            }
        }
    }

    #[test]
    fn every_error_variant_is_produced() {
        // Empty
        assert_eq!(Config::new(vec![]), Err(VarietyError::Empty));
        assert_eq!(family_f0(0), Err(VarietyError::Empty));
        assert_eq!(family_f1(0), Err(VarietyError::Empty));
        // TooMany
        let many: Vec<BigRational> = (0..=MAX_POINTS as i64).map(int).collect();
        assert_eq!(Config::new(many), Err(VarietyError::TooMany { got: MAX_POINTS + 1 }));
        assert_eq!(family_f0(MAX_POINTS + 1), Err(VarietyError::TooMany { got: MAX_POINTS + 1 }));
        // Coincident (every entry point takes a Config, so refusal is at construction)
        assert_eq!(
            Config::new(vec![int(0), int(1), int(0)]),
            Err(VarietyError::Coincident { first: 0, second: 2 })
        );
        // EqualArguments
        assert_eq!(view(&int(2), &int(2), &Cutoff::infinite()), Err(VarietyError::EqualArguments));
        // NonPositiveCutoff on every entry point that takes a radius
        assert_eq!(Cutoff::finite(int(0), ThetaAtR::C0), Err(VarietyError::NonPositiveCutoff));
        assert_eq!(Cutoff::finite(int(-1), ThetaAtR::C1), Err(VarietyError::NonPositiveCutoff));
        for bad in [int(0), int(-1)] {
            assert_eq!(render_table(&[8], &bad, &r(1, 2), &r(3, 2)), Err(VarietyError::NonPositiveCutoff));
            assert_eq!(render_table(&[8], &int(3), &bad, &r(3, 2)), Err(VarietyError::NonPositiveCutoff));
            assert_eq!(render_table(&[8], &int(3), &r(1, 2), &bad), Err(VarietyError::NonPositiveCutoff));
        }
        // ZeroDenominator
        assert_eq!(rat(1, 0), Err(VarietyError::ZeroDenominator));
        // WrongCount
        let two = cfg(&[int(0), int(1)]);
        let wrong = Err(VarietyError::WrongCount { expected: 3, got: 2 });
        assert_eq!(n3_k1_infinite_closed_form(&two), wrong);
        assert_eq!(n3_k1_infinite_pair_form(&two), wrong);
        assert_eq!(eq56_braces(&two, Eq56Reading::Literal), wrong);
    }

    #[test]
    fn fast_all_succeeds_on_valid_input() {
        let x = cfg(&[int(0), int(1), int(3)]);
        let all = variety_fast_all(&x, &Cutoff::infinite()).unwrap();
        assert_eq!(all, [r(49, 243), r(98, 243), r(98, 243)]);
    }

    #[test]
    fn rearrangement_equals_triple_sum_up_to_24() {
        let mut rng = Xorshift(0x9e37_79b9_7f4a_7c15);
        for n in 1..=24usize {
            let c = if n <= 12 { random_config(&mut rng, n) } else { random_config_dense(&mut rng, n) };
            let p = c.points();
            let tie = if n >= 2 { (&p[0] - &p[1]).abs() } else { int(1) };
            let cuts = [
                Cutoff::infinite(),
                fin(tie.clone(), ThetaAtR::C0),
                fin(tie, ThetaAtR::C1),
                fin(r(7, 2), ThetaAtR::C1),
            ];
            for cut in &cuts {
                for k in KR {
                    let reading = rd(k, cut.clone());
                    assert_eq!(variety(&c, &reading), variety_fast(&c, &reading), "N={n} {}", reading.name());
                }
            }
        }
    }

    #[test]
    #[ignore = "slow: cubic triple sum up to N = 64 (run with --release -- --ignored)"]
    fn rearrangement_equals_triple_sum_up_to_64() {
        let mut rng = Xorshift(0x2545_f491_4f6c_dd1d);
        // every reading and every cutoff at N = 13, 20, 33, 50, 64
        for n in [13usize, 20, 33, 50, 64] {
            let c = random_config_dense(&mut rng, n);
            let p = c.points();
            let tie = (&p[0] - &p[1]).abs();
            let cuts = [
                Cutoff::infinite(),
                fin(tie.clone(), ThetaAtR::C0),
                fin(tie, ThetaAtR::C1),
                fin(r(7, 2), ThetaAtR::C1),
            ];
            for cut in &cuts {
                for k in KR {
                    let reading = rd(k, cut.clone());
                    assert_eq!(variety(&c, &reading), variety_fast(&c, &reading), "N={n} {}", reading.name());
                }
            }
        }
        // every N = 1..64, one reading and one cutoff each (cycled)
        for n in 1..=64usize {
            let c = if n <= 12 { random_config(&mut rng, n) } else { random_config_dense(&mut rng, n) };
            let p = c.points();
            let tie = if n >= 2 { (&p[0] - &p[1]).abs() } else { int(1) };
            let cuts = [Cutoff::infinite(), fin(tie.clone(), ThetaAtR::C0), fin(tie, ThetaAtR::C1), fin(r(7, 2), ThetaAtR::C1)];
            let reading = rd(KR[n % 3], cuts[n % 4].clone());
            assert_eq!(variety(&c, &reading), variety_fast(&c, &reading), "N={n}");
        }
    }

    #[test]
    fn fisher_integrals_and_continuum_terms() {
        assert_eq!(fisher_integral_f1(), r(7, 96));
        assert_eq!(fisher_integral_f0(), int(0));
        assert_eq!(continuum_leading(&r(4, 9), &r(7, 96)), r(107, 288));
        // Algebra of the hand derivation at sample points (exact): with
        // x = s^2, rho = 1/(2s), rho'/rho = -1/(2 s^2), rho (rho'/rho)^2 dx/ds = s^(-4)/4.
        for (p, q) in [(11, 10), (3, 2), (17, 9), (19, 10)] {
            let s = r(p, q);
            let x = &s * &s;
            let rho = BigRational::one() / (int(2) * &s);
            let ratio = -(BigRational::one() / (int(2) * &x));
            let integrand_s = &rho * &ratio * &ratio * (int(2) * &s);
            assert_eq!(integrand_s, BigRational::one() / (int(4) * s.pow(4)));
            let rho_prime = (-(BigRational::one() / (int(2) * &s * &s))) / (int(2) * &s);
            assert_eq!(&rho_prime / &rho, ratio);
        }
    }

    #[test]
    fn families_have_declared_shape() {
        assert_eq!(family_f0(4).unwrap().points(), &[int(0), r(1, 4), r(1, 2), r(3, 4)]);
        assert_eq!(family_f1(2).unwrap().points(), &[r(25, 16), r(49, 16)]);
        for n in [8usize, 16] {
            assert_eq!(family_f0(n).unwrap().len(), n);
            assert_eq!(family_f1(n).unwrap().len(), n);
        }
    }

    #[test]
    fn eq56_readings() {
        let a = cfg(&[int(0), int(1), int(3)]);
        let b = cfg(&[int(0), int(2), int(6)]);
        let v = |x: &Config| var(x, KReading::K1, &Cutoff::infinite()).unwrap();
        assert_eq!(eq56_braces(&a, Eq56Reading::Literal), Ok(r(17, 36)));
        // E-A is not homogeneous (V scales by 1/4 under x -> 2x).
        let (la, lb) = (eq56_braces(&a, Eq56Reading::Literal).unwrap(), eq56_braces(&b, Eq56Reading::Literal).unwrap());
        assert_ne!(lb, la / int(4));
        assert_eq!(eq56_braces(&a, Eq56Reading::AllSquaredPrintedSigns), Ok(int(0)));
        assert_eq!(eq56_braces(&b, Eq56Reading::AllSquaredPrintedSigns), Ok(int(0)));
        let mut rng = Xorshift(5);
        for _ in 0..20 {
            let c = random_config(&mut rng, 3);
            assert_eq!(v(&c), r(2, 27) * eq56_braces(&c, Eq56Reading::AllSquaredAllPlus).unwrap());
        }
    }

    #[test]
    fn r_infinite_variety_is_a_sum_of_pair_terms() {
        // For R = inf (d = 1): sum_k (sum_i 1/(x_i - x_k))^2 = sum_k sum_i 1/(x_i - x_k)^2,
        // because the cyclic sum 1/((a-b)(a-c)) + 1/((b-a)(b-c)) + 1/((c-a)(c-b)) = 0
        // for distinct a, b, c kills every three-point cross term. Hence
        //   V/A (K1) = 4 (N-2)/N^3 sum_{i<j} 1/D_ij^2,
        //   V/A (K3) = 4 (N-1)/N^3 sum_{i<j} 1/D_ij^2.
        let mut rng = Xorshift(2024);
        for n in 2..=14usize {
            let c = random_config(&mut rng, n);
            let p = c.points();
            let mut pairs = zero();
            for i in 0..n {
                for j in (i + 1)..n {
                    pairs += BigRational::one() / sq(&(&p[i] - &p[j]));
                }
            }
            let nn = n as i64;
            let n3 = int(nn * nn * nn);
            let inf = Cutoff::infinite();
            assert_eq!(variety_fast(&c, &rd(KReading::K1, inf.clone())).unwrap(), int(4 * (nn - 2)) * &pairs / &n3);
            assert_eq!(variety_fast(&c, &rd(KReading::K3, inf)).unwrap(), int(4 * (nn - 1)) * &pairs / &n3);
        }
    }


    #[test]
    fn three_point_functions_refuse_wrong_counts() {
        for n in [1usize, 4] {
            let c = Config::new((0..n as i64).map(int).collect()).unwrap();
            let wrong = Err(VarietyError::WrongCount { expected: 3, got: n });
            assert_eq!(n3_k1_infinite_closed_form(&c), wrong);
            assert_eq!(n3_k1_infinite_pair_form(&c), wrong);
            for e in [Eq56Reading::Literal, Eq56Reading::AllSquaredPrintedSigns, Eq56Reading::AllSquaredAllPlus] {
                assert_eq!(eq56_braces(&c, e), wrong);
            }
        }
    }

    #[test]
    fn config_size_limit_is_exact() {
        let at: Vec<BigRational> = (0..MAX_POINTS as i64).map(int).collect();
        assert_eq!(Config::new(at).unwrap().len(), MAX_POINTS);
        let over: Vec<BigRational> = (0..=MAX_POINTS as i64).map(int).collect();
        assert_eq!(Config::new(over), Err(VarietyError::TooMany { got: MAX_POINTS + 1 }));
        assert!(!Config::new(vec![int(1)]).unwrap().is_empty());
        assert_eq!(family_f0(MAX_POINTS).map(|c| c.len()), Ok(MAX_POINTS));
        assert_eq!(f0_k1_infinite_closed_form(MAX_POINTS + 1), Err(VarietyError::TooMany { got: MAX_POINTS + 1 }));
        assert_eq!(f0_k1_infinite_lower_bound(MAX_POINTS + 1), Err(VarietyError::TooMany { got: MAX_POINTS + 1 }));
        assert_eq!(f0_k1_infinite_closed_form(0), Err(VarietyError::Empty));
        assert_eq!(f0_k1_infinite_lower_bound(0), Err(VarietyError::Empty));
    }

    #[test]
    fn render_table_refuses_bad_input_before_any_arithmetic() {
        let ok = (int(3), r(1, 2), r(3, 2));
        assert_eq!(render_table(&[0], &ok.0, &ok.1, &ok.2), Err(VarietyError::Empty));
        assert_eq!(render_declared_table(&[0]), Err(VarietyError::Empty));
        assert_eq!(render_declared_table(&[8, 0]), Err(VarietyError::Empty));
        assert_eq!(render_declared_table(&[MAX_POINTS + 1]), Err(VarietyError::TooMany { got: MAX_POINTS + 1 }));
        for bad in [int(0), int(-1)] {
            assert_eq!(render_table(&[], &bad, &ok.1, &ok.2), Err(VarietyError::NonPositiveCutoff));
            assert_eq!(render_table(&[], &ok.0, &bad, &ok.2), Err(VarietyError::NonPositiveCutoff));
            assert_eq!(render_table(&[], &ok.0, &ok.1, &bad), Err(VarietyError::NonPositiveCutoff));
        }
        assert!(render_table(&[], &ok.0, &ok.1, &ok.2).is_ok());
    }

    #[test]
    fn reading_names_are_exact() {
        let cases = [
            (KReading::K1, Cutoff::infinite(), "K1/R=inf"),
            (KReading::K2, Cutoff::infinite(), "K2/R=inf"),
            (KReading::K3, Cutoff::infinite(), "K3/R=inf"),
            (KReading::K1, fin(r(1, 2), ThetaAtR::C0), "K1/C0/R=1/2"),
            (KReading::K2, fin(r(1, 2), ThetaAtR::C0), "K2/C0/R=1/2"),
            (KReading::K3, fin(r(1, 2), ThetaAtR::C0), "K3/C0/R=1/2"),
            (KReading::K1, fin(int(2), ThetaAtR::C1), "K1/C1/R=2"),
            (KReading::K2, fin(int(2), ThetaAtR::C1), "K2/C1/R=2"),
            (KReading::K3, fin(int(2), ThetaAtR::C1), "K3/C1/R=2"),
        ];
        for (k, cutoff, name) in cases {
            assert_eq!(rd(k, cutoff).name(), name);
        }
        let c = fin(r(3, 4), ThetaAtR::C1);
        assert_eq!(c.radius(), Some(&r(3, 4)));
        assert_eq!(c.theta_at_r(), Some(ThetaAtR::C1));
        assert_eq!(Cutoff::infinite().radius(), None);
        assert_eq!(Cutoff::infinite().theta_at_r(), None);
    }

    #[test]
    fn rat_refuses_every_zero_denominator() {
        assert_eq!(rat(0, 0), Err(VarietyError::ZeroDenominator));
        assert_eq!(rat(5, 0), Err(VarietyError::ZeroDenominator));
        assert_eq!(rat(0, 3), Ok(int(0)));
        assert_eq!(rat(-6, 4), Ok(BigRational::new(BigInt::from(-3), BigInt::from(2))));
    }

    #[test]
    fn verdict_helpers_have_a_false_branch() {
        assert!(all_true(&[]));
        assert!(all_true(&[true, true]));
        assert!(!all_true(&[true, false]));
        assert!(!all_true(&[false, true]));
        // closed-form verdict: true on the right value, false on a wrong one
        let c = cfg(&[int(0), int(1), int(3)]);
        assert_eq!(n3_forms_agree(&c, &r(49, 243)), Ok(true));
        assert_eq!(n3_forms_agree(&c, &r(1, 2)), Ok(false));
        assert_eq!(n3_forms_agree(&cfg(&[int(0), int(1)]), &r(1, 2)), Err(VarietyError::WrongCount { expected: 3, got: 2 }));
        // cross-check: true for the two real evaluators, false when one is wrong
        assert_eq!(cross_check_with(variety, variety_fast), Ok(true));
        let wrong = |c: &Config, rd: &Reading| variety_fast(c, rd).map(|v| v + int(1));
        assert_eq!(cross_check_with(variety, wrong), Ok(false));
        assert_eq!(cross_check_with(wrong, variety_fast), Ok(false));
    }

    #[test]
    fn f0_closed_form_equals_triple_sum_and_bound_holds() {
        let inf = Cutoff::infinite();
        for n in 1..=24usize {
            let c = family_f0(n).unwrap();
            let closed = f0_k1_infinite_closed_form(n).unwrap();
            assert_eq!(variety(&c, &rd(KReading::K1, inf.clone())), Ok(closed.clone()), "N={n}");
            assert!(closed >= f0_k1_infinite_lower_bound(n).unwrap(), "N={n}");
        }
        for n in [32usize, 64, 100, 200] {
            let closed = f0_k1_infinite_closed_form(n).unwrap();
            let bound = f0_k1_infinite_lower_bound(n).unwrap();
            assert!(closed > bound, "N={n}"); // strict for N >= 3: the m = 2 term is positive
            assert_eq!(variety_fast(&family_f0(n).unwrap(), &rd(KReading::K1, inf.clone())), Ok(closed));
        }
        assert_eq!(f0_k1_infinite_closed_form(2), Ok(int(0)));
        assert_eq!(f0_k1_infinite_lower_bound(3), Ok(r(8, 3)));
        assert_eq!(f0_k1_infinite_closed_form(3), Ok(r(4, 3) * (int(2) + r(1, 4))));
    }

    #[test]
    fn summary_of_a_series() {
        let p = |n: usize, v: i64, g: i64| (n, int(v), int(g));
        let s = summarize(&[p(8, 10, -1), p(16, 20, 0), p(32, 50, 2)]).unwrap();
        assert!(s.increasing);
        assert_eq!(s.last_ratio, Some(r(5, 2)));
        assert!(!s.ratio_between_3_2_and_5_2); // 5/2 is not strictly below 5/2
        assert!(s.gap_abs_grows);
        assert_eq!(s.gap_signs, "-0+");
        let t = summarize(&[p(8, 10, 5), p(16, 20, 4), p(32, 20, 3)]).unwrap();
        assert!(!t.increasing);
        assert_eq!(t.last_ratio, Some(int(1)));
        assert!(!t.ratio_between_3_2_and_5_2);
        assert!(!t.gap_abs_grows);
        assert_eq!(t.gap_signs, "+++");
        let u = summarize(&[p(8, 10, 1), p(16, 20, 1), p(32, 50, 1)]).unwrap();
        assert_eq!(u.last_ratio, Some(r(5, 2)));
        let w = summarize(&[p(8, 0, 1), p(16, 0, 1)]).unwrap();
        assert_eq!(w.last_ratio, None);
        assert!(!w.increasing);
        let q = summarize(&[p(8, 10, 1), p(16, 20, 1), p(32, 40, 1)]).unwrap();
        assert!(q.ratio_between_3_2_and_5_2);
        assert_eq!(summarize(&[p(8, 1, 1)]), None);
        assert_eq!(summarize(&[]), None);
    }

    #[test]
    fn table_rows_n8_n16_match_the_recorded_table() {
        let recorded = include_str!("../../../../dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt");
        let out = render_declared_table(&[8, 16]).unwrap();
        let marker8 = "\n-- N = 8\n";
        let marker32 = "\n-- N = 32\n";
        let (io, ir) = (out.find(marker8).unwrap(), recorded.find(marker8).unwrap());
        assert_eq!(&out[..io], &recorded[..ir], "decisions and header differ");
        let summary_at = out.find("\n== SUMMARY").unwrap();
        assert_eq!(&out[io..summary_at], &recorded[ir..recorded.find(marker32).unwrap()], "N = 8, 16 rows differ");
        // the summary of a two-entry list is computed from those rows
        assert!(out[summary_at..].contains("F0/K1/c/inf: V/A strictly increases at every step: yes"));
    }

    #[test]
    #[ignore = "slow: about three minutes in release (run with --release -- --ignored)"]
    fn full_table_matches_the_recorded_table() {
        let out = render_declared_table(&DECLARED_NS).unwrap();
        if std::env::var("TFQM_WRITE_EVIDENCE").is_ok() {
            std::fs::write(evidence_path("table_output.txt"), &out).unwrap();
        }
        assert_eq!(out, include_str!("../../../../dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt"));
    }
}
