//! DER-12301 and DER-12302. Which separable readouts keep weight under two-sector mixing on
//! Gaussian integers, and why finite bookkeeping does not force weight keeping (OWE-10300).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.MixingClassification`
//!   (`lean4/WitnessedDifference/MixingClassification.lean`): `qf`, `KeepsAt`, `classification`,
//!   `nonneg_iff_psd`, `quarter_turn_iff`, `anisotropic_keeps`, `no_finite_test_suffices`,
//!   `S17`, `qloc`, `s17_passes`, `s17_no_global_extension`.
//! - `WitnessedDifference.WeightKeepingNotForced`
//!   (`lean4/WitnessedDifference/WeightKeepingNotForced.lean`): `M`, `I`, `InC`, `InD`, `R1`,
//!   `bijection`, `r1_additive`, `no_common_scale`.
//!
//! Legacy source: none. Milestone 3 (L1 to L2). Integers only, no floats. Rational forms are
//! replayed after clearing denominators (weight keeping is homogeneous, so a form and its
//! integer multiple keep weight together). Finite boxes are a mirror, not a proof.
//!
//! Range: every operation is exact or fails. `try_qf` and `try_keeps_at` return
//! [`OutOfRange`] when an intermediate value leaves `i64` / `i128`; the other functions use
//! checked arithmetic and panic with an explicit out-of-range message, in debug and release
//! builds alike. An overflow is never turned into a mathematical verdict. `psd` is exact on all
//! of `i64`.

/// A Gaussian integer `m + n i` as `(m, n)`.
pub type P = (i64, i64);

/// An exact value did not fit the fixed-width integers. Not a verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfRange;

const OUT_OF_RANGE: &str = "mixing_classification: exact value out of the i64/i128 range (no verdict)";

/// Unwrap a checked operation or stop with the explicit out-of-range message.
fn ck<T>(x: Option<T>) -> T {
    x.expect(OUT_OF_RANGE)
}

fn add64(a: i64, b: i64) -> i64 {
    ck(a.checked_add(b))
}

fn sub64(a: i64, b: i64) -> i64 {
    ck(a.checked_sub(b))
}

fn neg64(a: i64) -> i64 {
    ck(a.checked_neg())
}

/// Lean `qf`: `A m^2 + D m n + C n^2` (with `D = 2B`).
pub fn try_qf(a: i64, d: i64, c: i64, z: P) -> Result<i128, OutOfRange> {
    let (m, n) = (z.0 as i128, z.1 as i128);
    let t = |k: i64, x: i128, y: i128| (k as i128).checked_mul(x)?.checked_mul(y);
    t(a, m, m)
        .and_then(|x| x.checked_add(t(d, m, n)?))
        .and_then(|x| x.checked_add(t(c, n, n)?))
        .ok_or(OutOfRange)
}

/// [`try_qf`], stopping with the out-of-range message instead of a value.
pub fn qf(a: i64, d: i64, c: i64, z: P) -> i128 {
    ck(try_qf(a, d, c, z).ok())
}

/// Lean `KeepsAt` at scale `p / q` for sector functions `u`, `v`, exact or [`OutOfRange`].
pub fn try_keeps_at(
    u: &dyn Fn(P) -> i128,
    v: &dyn Fn(P) -> i128,
    p: i128,
    q: i128,
    a: P,
    b: P,
) -> Result<bool, OutOfRange> {
    let s = (a.0.checked_add(b.0).ok_or(OutOfRange)?, a.1.checked_add(b.1).ok_or(OutOfRange)?);
    let d = (a.0.checked_sub(b.0).ok_or(OutOfRange)?, a.1.checked_sub(b.1).ok_or(OutOfRange)?);
    let lhs = u(s).checked_add(v(d)).and_then(|x| q.checked_mul(x)).ok_or(OutOfRange)?;
    let rhs = u(a).checked_add(v(b)).and_then(|x| p.checked_mul(x)).ok_or(OutOfRange)?;
    Ok(lhs == rhs)
}

/// [`try_keeps_at`], stopping with the out-of-range message instead of a verdict.
pub fn keeps_at(u: &dyn Fn(P) -> i128, v: &dyn Fn(P) -> i128, p: i128, q: i128, a: P, b: P) -> bool {
    ck(try_keeps_at(u, v, p, q, a, b).ok())
}

/// All Gaussian integers with both parts in `-r..=r`.
pub fn gaussian_box(r: i64) -> Vec<P> {
    let mut out = Vec::new();
    for m in -r..=r {
        for n in -r..=r {
            out.push((m, n));
        }
    }
    out
}

/// The six forms of the source table as integer triples `(A, D, C)`; the last is
/// `6 (m^2 / 2 + 2 m n / 3 + n^2)`.
pub const SIX_FORMS: [(i64, i64, i64); 6] = [(1, 0, 1), (1, 0, 0), (1, 2, 1), (1, 0, 2), (2, 2, 3), (3, 4, 6)];

/// Count the exact mixing checks `qf(a+b) + qf(a-b) = 2 (qf a + qf b)` over the box, and
/// return (checks run, checks passed).
pub fn six_form_checks(r: i64) -> (usize, usize) {
    let bx = gaussian_box(r);
    let mut run = 0;
    let mut ok = 0;
    for &(a, d, c) in SIX_FORMS.iter() {
        let f = move |z: P| qf(a, d, c, z);
        for &x in &bx {
            for &y in &bx {
                run += 1;
                if keeps_at(&f, &f, 2, 1, x, y) {
                    ok += 1;
                }
            }
        }
    }
    (run, ok)
}

/// Lean `nonneg_iff_psd`, right side.
pub fn psd(a: i64, d: i64, c: i64) -> bool {
    // exact on all of i64: d² < 2^126 and 4ac < 2^128 fit u128 once a, c >= 0
    a >= 0 && c >= 0 && (d.unsigned_abs() as u128).pow(2) <= 4 * (a as u128) * (c as u128)
}

/// Nonnegativity of the form on the box.
pub fn nonneg_on_box(a: i64, d: i64, c: i64, r: i64) -> bool {
    gaussian_box(r).into_iter().all(|z| qf(a, d, c, z) >= 0)
}

/// Lean `rot`: `z -> i z`.
pub fn rot(z: P) -> P {
    (neg64(z.1), z.0)
}

/// Quarter-turn invariance of the form on the box.
pub fn quarter_turn_on_box(a: i64, d: i64, c: i64, r: i64) -> bool {
    gaussian_box(r).into_iter().all(|z| qf(a, d, c, rot(z)) == qf(a, d, c, z))
}

/// Lean `axial`.
pub fn axial(x: P) -> [(P, P); 4] {
    [(x, (0, 0)), ((0, 0), x), ((neg64(x.0), neg64(x.1)), (0, 0)), ((0, 0), (neg64(x.0), neg64(x.1)))]
}

/// Lean `S17`.
pub fn s17() -> Vec<(P, P)> {
    let mut s = Vec::new();
    for x in [(1, 0), (0, 1), (1, 1), (1, -1)] {
        s.extend_from_slice(&axial(x));
    }
    s.push(((1, 0), (0, 1)));
    s
}

/// Lean `qloc`: local data `(A, C, D+, D-) = (1, 0, 2, 0)`, zero elsewhere.
pub fn qloc(z: P) -> i128 {
    match z {
        (1, 0) | (-1, 0) => 1,
        (1, 1) | (-1, -1) => 2,
        _ => 0,
    }
}

/// Lean `uPert` with `z* = (zs, 0)`: `|z|^2` plus one unit at `z*`.
pub fn u_pert(zs: i64, z: P) -> i128 {
    ck(qf(1, 0, 1, z).checked_add(if z == (zs, 0) { 1 } else { 0 }))
}

/// Lean `M` of `WeightKeepingNotForced`.
pub fn mix(s: P) -> P {
    (add64(s.0, s.1), sub64(s.0, s.1))
}

/// Lean `I`: the integer decoder (Euclidean division by 2; exact on the output alphabet).
pub fn decode(t: P) -> P {
    (add64(t.0, t.1).div_euclid(2), sub64(t.0, t.1).div_euclid(2))
}

/// Lean `InC`.
pub fn in_c(n: i64, s: P) -> bool {
    n >= 0 && s.0.unsigned_abs() <= n as u64 && s.1.unsigned_abs() <= n as u64
}

/// Lean `InD`.
pub fn in_d(n: i64, t: P) -> bool {
    let (u, v) = (t.0 as i128 + t.1 as i128, t.0 as i128 - t.1 as i128);
    v.rem_euclid(2) == 0 && u.abs() <= 2 * n as i128 && v.abs() <= 2 * n as i128
}

/// Lean `R1`: `|a| + |b|`.
pub fn r1(s: P) -> u64 {
    ck(s.0.unsigned_abs().checked_add(s.1.unsigned_abs()))
}

/// The set of rational scales `R1(M s) / R1(s)` on `C n`, as reduced pairs `(num, den)`,
/// skipping the empty record.
pub fn r1_scales(n: i64) -> Vec<(u64, u64)> {
    let mut out: Vec<(u64, u64)> = Vec::new();
    for s in gaussian_box(n) {
        let den = r1(s);
        if den == 0 {
            continue;
        }
        let num = r1(mix(s));
        let g = gcd(num, den);
        let r = (num / g, den / g);
        if !out.contains(&r) {
            out.push(r);
        }
    }
    out.sort();
    out
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

// ---------------------------------------------------------------------------------------------
// DER-12303: N sectors, sign matrices (Lean `WitnessedDifference.SignMatrixMixing`).

/// A square integer matrix, row major.
pub type Mat = Vec<Vec<i64>>;

/// Apply `T` to a state of Gaussian integers.
pub fn apply(t: &Mat, a: &[P]) -> Vec<P> {
    t.iter()
        .map(|row| {
            row.iter().zip(a).fold((0i64, 0i64), |acc, (&c, &z)| {
                    (ck(c.checked_mul(z.0).and_then(|x| x.checked_add(acc.0))), ck(c.checked_mul(z.1).and_then(|x| x.checked_add(acc.1))))
                })
        })
        .collect()
}

/// `Tᵀ T`.
pub fn gram(t: &Mat) -> Mat {
    let n = t.len();
    (0..n).map(|j| (0..n).map(|l| (0..n).fold(0i64, |acc, i| ck(t[i][j].checked_mul(t[i][l]).and_then(|x| x.checked_add(acc))))).collect()).collect()
}

/// `Tᵀ diag(w) T`.
pub fn weighted_gram(t: &Mat, w: &[i64]) -> Mat {
    let n = t.len();
    (0..n).map(|j| (0..n).map(|l| (0..n).fold(0i64, |acc, i| ck(t[i][j].checked_mul(w[i]).and_then(|x| x.checked_mul(t[i][l])).and_then(|x| x.checked_add(acc))))).collect()).collect()
}

/// `k I`.
pub fn scalar(n: usize, k: i64) -> Mat {
    (0..n).map(|j| (0..n).map(|l| if j == l { k } else { 0 }).collect()).collect()
}

/// Sylvester `H_{2^k}`.
pub fn sylvester(k: u32) -> Mat {
    let mut h: Mat = vec![vec![1]];
    for _ in 0..k {
        let n = h.len();
        let mut g = vec![vec![0; 2 * n]; 2 * n];
        for i in 0..n {
            for j in 0..n {
                g[i][j] = h[i][j];
                g[i][j + n] = h[i][j];
                g[i + n][j] = h[i][j];
                g[i + n][j + n] = -h[i][j];
            }
        }
        h = g;
    }
    h
}

/// The cyclic map `a_j -> a_j + a_{j+1}`.
pub fn cyclic(n: usize) -> Mat {
    (0..n).map(|i| (0..n).map(|j| if j == i || j == (i + 1) % n { 1 } else { 0 }).collect()).collect()
}

/// Separable readout with sector functions `u`.
pub fn readout(u: &[&dyn Fn(P) -> i128], a: &[P]) -> i128 {
    u.iter().zip(a).fold(0i128, |acc, (f, &z)| ck(acc.checked_add(f(z))))
}

/// All states in `{0, 1, i}^n`.
pub fn zero_one_i_states(n: usize) -> Vec<Vec<P>> {
    let vals = [(0, 0), (1, 0), (0, 1)];
    let mut out = vec![vec![]];
    for _ in 0..n {
        out = out.into_iter().flat_map(|s: Vec<P>| vals.iter().map(move |&v| { let mut t = s.clone(); t.push(v); t })).collect();
    }
    out
}

/// Count `(run, passed)` of `R(T a) = N R(a)` with all sectors one of the six forms, over
/// `{0, 1, i}^N`.
pub fn hadamard_form_checks(k: u32) -> (usize, usize) {
    let t = sylvester(k);
    let n = t.len();
    let states = zero_one_i_states(n);
    let (mut run, mut ok) = (0, 0);
    for &(a, d, c) in SIX_FORMS.iter() {
        let f = move |z: P| qf(a, d, c, z);
        let fs: Vec<&dyn Fn(P) -> i128> = (0..n).map(|_| &f as &dyn Fn(P) -> i128).collect();
        for s in &states {
            run += 1;
            if readout(&fs, &apply(&t, s)) == (n as i128) * readout(&fs, s) {
                ok += 1;
            }
        }
    }
    (run, ok)
}

/// Over all 2^16 sign matrices of order 4: (number with `Tᵀ T = 4 I`, number on which the
/// common `|z|²` keeps weight at scale 4 on the six states `e_j + e_l`, number in both).
pub fn sign_matrix_census_4() -> (usize, usize, usize) {
    let norm = |z: P| qf(1, 0, 1, z);
    let fs: Vec<&dyn Fn(P) -> i128> = (0..4).map(|_| &norm as &dyn Fn(P) -> i128).collect();
    let (mut orth, mut pass, mut both) = (0, 0, 0);
    for bits in 0u32..(1 << 16) {
        let t: Mat = (0..4).map(|i| (0..4).map(|j| if bits >> (4 * i + j) & 1 == 1 { -1 } else { 1 }).collect()).collect();
        let o = gram(&t) == scalar(4, 4);
        let mut p = true;
        for j in 0..4 {
            for l in (j + 1)..4 {
                let mut s = vec![(0, 0); 4];
                s[j] = (1, 0);
                s[l] = (1, 0);
                if readout(&fs, &apply(&t, &s)) != 4 * readout(&fs, &s) {
                    p = false;
                }
            }
        }
        orth += o as usize;
        pass += p as usize;
        both += (o && p) as usize;
    }
    (orth, pass, both)
}

/// Sampled cyclic census: sector values `u_j(±1)` in `{0,1,2}` (zero elsewhere), scales
/// `p/q` in {1/2, 1, 3/2, 2, 3, 4}, tests `±e_j` and `(1, -1, 0, …)`. Returns the number of
/// (assignment, scale) pairs that pass and how many of them are nonzero.
pub fn cyclic_sampled_census(n: usize) -> (usize, usize) {
    let t = cyclic(n);
    let scales = [(1i128, 2i128), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1)];
    let mut tests: Vec<Vec<P>> = Vec::new();
    for j in 0..n {
        for sgn in [1i64, -1] {
            let mut s = vec![(0, 0); n];
            s[j] = (sgn, 0);
            tests.push(s);
        }
    }
    let mut s = vec![(0, 0); n];
    s[0] = (1, 0);
    s[1] = (-1, 0);
    tests.push(s);
    let total = 3usize.pow(2 * n as u32);
    let (mut passed, mut nonzero) = (0, 0);
    for code in 0..total {
        // values[j][0] = u_j(1), values[j][1] = u_j(-1)
        let mut c = code;
        let mut vals = vec![[0i128; 2]; n];
        for v in vals.iter_mut() {
            v[0] = (c % 3) as i128;
            c /= 3;
            v[1] = (c % 3) as i128;
            c /= 3;
        }
        let u = |j: usize, z: P| -> i128 {
            match z {
                (1, 0) => vals[j][0],
                (-1, 0) => vals[j][1],
                _ => 0,
            }
        };
        let r = |a: &[P]| -> i128 { a.iter().enumerate().map(|(j, &z)| u(j, z)).sum() };
        for &(p, q) in &scales {
            if tests.iter().all(|s| q * r(&apply(&t, s)) == p * r(s)) {
                passed += 1;
                if code != 0 {
                    nonzero += 1;
                }
            }
        }
    }
    (passed, nonzero)
}

// ---------------------------------------------------------------------------------------------
// DER-12304: inner separability (Lean `WitnessedDifference.InnerSeparability`).

/// `M (m, n) = (m + n, m - n)` on one pair.
pub fn m_map(z: P) -> P {
    (add64(z.0, z.1), sub64(z.0, z.1))
}

/// `M' (m, n) = (m - n, m + n)` on one pair.
pub fn m_prime(z: P) -> P {
    (sub64(z.0, z.1), add64(z.0, z.1))
}

/// Does the form keep weight at scale 2 under `map` on the box?
pub fn form_law_on_box(a: i64, d: i64, c: i64, map: fn(P) -> P, r: i64) -> bool {
    gaussian_box(r).into_iter().all(|z| qf(a, d, c, map(z)) == ck(qf(a, d, c, z).checked_mul(2)))
}

/// Lean `q3`: split readout by residues mod 3.
pub fn q3(z: P) -> i128 {
    (if z.0.rem_euclid(3) == 0 { 0 } else { 1 }) + (if z.1.rem_euclid(3) == 0 { 0 } else { 1 })
}

/// Typed depth `k`: a state of `2^k` integers read in consecutive pairs by `3m² + 2mn + n²`
/// (the form `I_{2^(k-1)} ⊗ Q*`), mixed by `M` on each pair. Returns whether the readout
/// doubles on every state with entries in `-1..=1`.
pub fn depth_block_keeps(k: u32) -> bool {
    let len = 1usize << k;
    let total = 3usize.pow(len as u32);
    (0..total).all(|mut code| {
        let mut x = vec![0i64; len];
        for v in x.iter_mut() {
            *v = (code % 3) as i64 - 1;
            code /= 3;
        }
        let read = |y: &[i64]| -> i128 { y.chunks(2).map(|p| qf(3, 2, 1, (p[0], p[1]))).sum() };
        let mixed: Vec<i64> = x.chunks(2).flat_map(|p| { let (u, v) = m_map((p[0], p[1])); [u, v] }).collect();
        read(&mixed) == 2 * read(&x)
    })
}

// ---- DER-12305: where the unit of the square readout comes from ----

/// The square readout of unit weight, `m² + n²`.
pub fn e_norm(z: P) -> i128 {
    let (m, n) = (z.0 as i128, z.1 as i128);
    ck((m * m).checked_add(n * n))
}

/// The mark count `|m| + |n|`.
pub fn mark(z: P) -> i128 {
    (z.0 as i128).abs() + (z.1 as i128).abs()
}

fn gcd_i(a: i128, b: i128) -> i128 {
    if b == 0 { a.abs() } else { gcd_i(b, a % b) }
}

/// The gcd of the values of `w · E` on the box of radius `r`.
pub fn value_gcd_on_box(w: i128, r: i64) -> i128 {
    gaussian_box(r).into_iter().fold(0, |g, z| gcd_i(g, ck(w.checked_mul(e_norm(z)))))
}

/// The coprime weight `w = den / num` for the lattice `M^r ℤ²` (`r` in -1..=1), as a reduced
/// fraction `(num, den)`, read from the gcd of the norm values on the box of radius `box_r`.
pub fn coprime_weight_on_lattice(r: i32, box_r: i64) -> (i128, i128) {
    // values of E on M^r z, with a common denominator of 4 for r = -1
    let (g, den) = match r {
        0 => (gaussian_box(box_r).into_iter().fold(0, |g, z| gcd_i(g, e_norm(z))), 1),
        1 => (gaussian_box(box_r).into_iter().fold(0, |g, z| gcd_i(g, e_norm(m_map(z)))), 1),
        -1 => (gaussian_box(box_r).into_iter().fold(0, |g, z| gcd_i(g, e_norm(m_map(z)))), 4),
        _ => panic!("r outside -1..=1"),
    };
    // least positive value is g / den; coprime w = den / g
    let h = gcd_i(den, g);
    (den / h, g / h)
}
