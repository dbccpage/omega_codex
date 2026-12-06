//! Clock-invariant jet rank and equality-locus ranks at the center triple.
//!
//! The witness vector and the symmetry action are transcribed from Noah
//! Erlwein's `mub6_t1_exact_attainment.py`, member of `T1-center-proof.zip`,
//! SHA-256 `fbf281b1994a55b5c7ac16380607c40d47080686c9d8b671671f6bc542b1e869`.
//! Specialization follows his `check_double_point_rank.py` and
//! `check_cubic_locus.py`: split primes, a primitive 24th root, and the
//! positive square root of the specialized radicand. No floating point.

use crate::arithmetic::cyclotomic::Cyc24;
use crate::arithmetic::rational::{rq, Rational};
use num_bigint::{BigInt, Sign};

pub const WITNESS_MEMBER_SHA256: &str =
    "fbf281b1994a55b5c7ac16380607c40d47080686c9d8b671671f6bc542b1e869";
pub const SPLIT_PRIMES: [u64; 2] = [1009, 1033];
const CLOCK_CLASSES: usize = 12;
const JET_ROWS_PER_CLASS: usize = 11;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CenterCheckOptions {
    /// Skip the last of the 12 clock classes in the jet matrix.
    pub omit_last_clock_class: bool,
    /// Add 1 to the constant term of the first eigenbasis coordinate.
    pub alter_first_coordinate: bool,
    /// Drop the last of the 36 symmetry images before cubic evaluation.
    pub omit_last_cubic_point: bool,
}

impl Default for CenterCheckOptions {
    fn default() -> Self {
        Self {
            omit_last_clock_class: false,
            alter_first_coordinate: false,
            omit_last_cubic_point: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct JetCertificate {
    pub prime: u64,
    pub zeta24: u64,
    pub radical: u64,
    pub ray_count: usize,
    pub rows: usize,
    pub columns: usize,
    pub rank: usize,
    pub minor_determinant: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct LocusCertificate {
    pub prime: u64,
    pub ray_count: usize,
    pub cubic_eval_rank: usize,
    pub vanishing_cubic_dimension: usize,
    pub quartic_rank: usize,
    pub quartic_ambient: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct CenterReport {
    pub jets: Vec<JetCertificate>,
    pub loci: Vec<LocusCertificate>,
    /// `columns - rank` when every jet has 1,048 columns and rank 132.
    pub kernel_dimension: Option<u32>,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct L1 {
    pub(super) p: Cyc24,
    pub(super) q: Cyc24,
}

impl L1 {
    pub(super) fn base(p: Cyc24) -> Self {
        Self {
            p,
            q: Cyc24::zero(),
        }
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        Self {
            p: self.p.add(&other.p),
            q: self.q.add(&other.q),
        }
    }

    pub(super) fn mul_cyc(&self, factor: &Cyc24) -> Self {
        Self {
            p: self.p.mul(factor),
            q: self.q.mul(factor),
        }
    }

    /// Multiply in the quadratic extension with real generator r and r² = delta.
    pub(super) fn mul(&self, other: &Self, delta: &Cyc24) -> Self {
        Self {
            p: self.p.mul(&other.p).add(&self.q.mul(&other.q).mul(delta)),
            q: self.p.mul(&other.q).add(&self.q.mul(&other.p)),
        }
    }

    pub(super) fn conj(&self) -> Self {
        Self {
            p: self.p.conj(),
            q: self.q.conj(),
        }
    }
}

fn surd(a: i64, b: i64, c: i64, d: i64, den: i64) -> Cyc24 {
    let sqrt2 = Cyc24::sqrt2();
    let sqrt3 = Cyc24::sqrt3();
    let sqrt6 = sqrt2.mul(&sqrt3);
    Cyc24::from_int(a)
        .add(&sqrt2.mul(&Cyc24::from_int(b)))
        .add(&sqrt3.mul(&Cyc24::from_int(c)))
        .add(&sqrt6.mul(&Cyc24::from_int(d)))
        .mul(&Cyc24::rat(rq(1, den)))
}

fn cyc8(coeffs: [(i64, i64); 8]) -> Cyc24 {
    let mut value = Cyc24::zero();
    for (index, (num, den)) in coeffs.into_iter().enumerate() {
        value.a[index] = rq(num, den);
    }
    value
}

pub(super) fn witness_delta() -> Cyc24 {
    surd(24797, 0, -3558, 0, 128018)
}

pub(super) fn witness_state(first_offset: i64) -> [L1; 6] {
    let mut w0 = [
        cyc8([
            (0, 1),
            (1, 3),
            (0, 1),
            (-2, 3),
            (1, 1),
            (-2, 3),
            (0, 1),
            (1, 3),
        ]),
        cyc8([
            (-1, 1),
            (1, 3),
            (0, 1),
            (1, 3),
            (0, 1),
            (1, 3),
            (0, 1),
            (-2, 3),
        ]),
        cyc8([
            (0, 1),
            (4, 3),
            (0, 1),
            (-2, 3),
            (0, 1),
            (-2, 3),
            (0, 1),
            (-2, 3),
        ]),
        cyc8([
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (-1, 1),
            (0, 1),
            (0, 1),
            (0, 1),
        ]),
        cyc8([
            (1, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
        ]),
        cyc8([
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
        ]),
    ];
    let w1 = [
        cyc8([
            (1, 5),
            (2, 5),
            (0, 1),
            (-1, 5),
            (-1, 5),
            (-1, 5),
            (0, 1),
            (-1, 5),
        ]),
        cyc8([
            (0, 1),
            (-1, 5),
            (0, 1),
            (2, 5),
            (1, 5),
            (2, 5),
            (0, 1),
            (-1, 5),
        ]),
        cyc8([
            (-1, 5),
            (-1, 5),
            (0, 1),
            (-1, 5),
            (0, 1),
            (-1, 5),
            (0, 1),
            (2, 5),
        ]),
        cyc8([
            (1, 5),
            (2, 5),
            (0, 1),
            (-1, 5),
            (-1, 5),
            (-1, 5),
            (0, 1),
            (-1, 5),
        ]),
        cyc8([
            (0, 1),
            (-1, 5),
            (0, 1),
            (2, 5),
            (1, 5),
            (2, 5),
            (0, 1),
            (-1, 5),
        ]),
        cyc8([
            (1, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
            (0, 1),
        ]),
    ];
    w0[0] = w0[0].add(&Cyc24::from_int(first_offset));
    let lam00 = surd(3192, -633, -326, 87, 50600);
    let e2 = surd(-46, 94, -92, 89, 5060);
    let qb = surd(276, -267, 46, -94, 2530);
    let zeta2_over_4 = Cyc24::zeta24(2).mul(&Cyc24::rat(rq(1, 4)));
    let lam01 = L1 {
        p: e2.add(&zeta2_over_4.mul(&qb)),
        q: zeta2_over_4,
    };
    let mut state = std::array::from_fn(|_| L1::base(Cyc24::zero()));
    for index in 0..6 {
        let from_w0 = L1::base(lam00.mul(&w0[index]));
        let from_w1 = lam01.mul_cyc(&w1[index]);
        state[index] = from_w0.add(&from_w1);
    }
    state
}

// The deposited file records delta, then the p and q power-basis coefficients
// of each coordinate p + q sqrt(delta). Compare in characteristic zero.
fn matches_deposit(delta: &Cyc24, state: &[L1; 6]) -> bool {
    let mut expected = include_str!("../tests/fixtures/center_witness.txt").split_whitespace();
    let rows = std::iter::once(delta).chain(state.iter().flat_map(|z| [&z.p, &z.q]));
    rows.flat_map(|row| &row.a)
        .all(|r| expected.next() == Some(r.to_string().as_str()))
        && expected.next().is_none()
}

fn mod_big(value: &BigInt, prime: u64) -> u64 {
    let modulus = BigInt::from(prime);
    let mut reduced = value % &modulus;
    if reduced.sign() == Sign::Minus {
        reduced += &modulus;
    }
    reduced.iter_u64_digits().next().unwrap_or(0)
}

fn residue(value: &Rational, prime: u64) -> Result<u64, String> {
    let den = mod_big(value.denom(), prime);
    if den == 0 {
        return Err(format!("denominator is 0 modulo {prime}"));
    }
    Ok(mod_big(value.numer(), prime) * mod_inv(den, prime)? % prime)
}

fn mod_inv(value: u64, prime: u64) -> Result<u64, String> {
    let mut old_r = value as i64;
    let mut r = prime as i64;
    let mut old_s = 1i64;
    let mut s = 0i64;
    while r != 0 {
        let q = old_r / r;
        let next_r = old_r - q * r;
        old_r = r;
        r = next_r;
        let next_s = old_s - q * s;
        old_s = s;
        s = next_s;
    }
    if old_r != 1 {
        return Err(format!("{value} is not invertible modulo {prime}"));
    }
    Ok(old_s.rem_euclid(prime as i64) as u64)
}

fn pow_mod(base: u64, exponent: i32, prime: u64) -> Result<u64, String> {
    if exponent < 0 {
        return Ok(mod_inv(pow_mod(base, -exponent, prime)?, prime)?);
    }
    let mut result = 1u64;
    let mut square = base % prime;
    let mut exp = exponent as u64;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * square % prime;
        }
        square = square * square % prime;
        exp >>= 1;
    }
    Ok(result)
}

fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

struct Split {
    zeta: u64,
    root: u64,
}

fn specialize(delta: &Cyc24, prime: u64) -> Result<Split, String> {
    if !is_prime(prime) || (prime - 1) % 24 != 0 {
        return Err(format!(
            "{prime} is not a split prime for the 24th cyclotomic"
        ));
    }
    let mut zeta = None;
    for candidate in 2..prime {
        if pow_mod(candidate, 24, prime)? == 1
            && pow_mod(candidate, 12, prime)? != 1
            && pow_mod(candidate, 8, prime)? != 1
        {
            zeta = Some(candidate);
            break;
        }
    }
    let zeta = zeta.ok_or("no primitive 24th root")?;
    let delta = base(delta, zeta, prime)?;
    if delta == 0 {
        return Err("radicand specializes to 0".into());
    }
    let root = (1..prime)
        .find(|r| r * r % prime == delta)
        .ok_or("radicand is not a square at this prime")?;
    Ok(Split { zeta, root })
}

fn base(value: &Cyc24, zeta: u64, prime: u64) -> Result<u64, String> {
    let mut acc = 0u64;
    let mut power = 1u64;
    for coefficient in &value.a {
        acc = (acc + residue(coefficient, prime)? * power) % prime;
        power = power * zeta % prime;
    }
    Ok(acc)
}

fn ext(value: &L1, split: &Split, prime: u64) -> Result<u64, String> {
    let left = base(&value.p, split.zeta, prime)?;
    let right = base(&value.q, split.zeta, prime)?;
    Ok((left + split.root * right) % prime)
}

fn monomials(degree: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut current = vec![0; degree];
    fn rec(
        start: usize,
        pos: usize,
        degree: usize,
        current: &mut [usize],
        out: &mut Vec<Vec<usize>>,
    ) {
        if pos == degree {
            out.push(current.to_vec());
            return;
        }
        for variable in start..6 {
            current[pos] = variable;
            rec(variable, pos + 1, degree, current, out);
        }
    }
    if degree == 0 {
        out.push(Vec::new());
    } else {
        rec(0, 0, degree, &mut current, &mut out);
    }
    out
}

fn vimage(
    x: &[u64; 6],
    xb: &[u64; 6],
    a: usize,
    b: usize,
    e: usize,
    k: usize,
    zeta: u64,
    prime: u64,
) -> Result<([u64; 6], [u64; 6]), String> {
    let mut y = [0u64; 6];
    let mut yb = [0u64; 6];
    let (v, vb) = if k == 0 { (x, xb) } else { (xb, x) };
    for i in 0..6 {
        let (t, u) = (i / 3, i % 3);
        let j = 3 * (t ^ e) + (u + a) % 3;
        let exponent = (8 * b * u) as i32 + if e == 0 { 0 } else { 6 * (1 - 2 * t as i32) };
        y[j] = pow_mod(zeta, exponent, prime)? * v[i] % prime;
        yb[j] = pow_mod(zeta, -exponent, prime)? * vb[i] % prime;
    }
    Ok((y, yb))
}

fn normalize(v: &[u64; 6], prime: u64) -> Result<[u64; 6], String> {
    if v[0] == 0 {
        return Err("projective pivot coordinate is 0".into());
    }
    let inv = mod_inv(v[0], prime)?;
    Ok(std::array::from_fn(|i| v[i] * inv % prime))
}

fn minor_rank(rows: &[Vec<u64>], prime: u64) -> Result<(usize, u64), String> {
    if rows.is_empty() || rows[0].is_empty() {
        return Err("rank is undefined for an empty matrix".into());
    }
    let mut mat = rows.to_vec();
    let mut k = 0usize;
    let mut row_ids: Vec<_> = (0..rows.len()).collect();
    let mut det = 1u64;
    for column in 0..mat[0].len() {
        let pivot = (k..mat.len()).find(|i| mat[*i][column] != 0);
        let Some(pivot) = pivot else { continue };
        mat.swap(k, pivot);
        row_ids.swap(k, pivot);
        let pv = mat[k][column];
        det = det * pv % prime;
        let inverse = mod_inv(pv, prime)?;
        for i in (k + 1)..mat.len() {
            let factor = mat[i][column] * inverse % prime;
            if factor == 0 {
                continue;
            }
            for j in column..mat[0].len() {
                mat[i][j] = (mat[i][j] + prime - factor * mat[k][j] % prime) % prime;
            }
        }
        k += 1;
        if k == mat.len() {
            break;
        }
    }
    // Restore the original order of the selected rows of this minor.
    for (i, row) in row_ids[..k].iter().enumerate() {
        if row_ids[..i].iter().filter(|prior| *prior > row).count() % 2 == 1 {
            det = (prime - det) % prime;
        }
    }
    Ok((k, det))
}

fn right_kernel(rows: &[Vec<u64>], prime: u64) -> Result<Vec<Vec<u64>>, String> {
    let width = rows[0].len();
    let mut mat = rows.to_vec();
    let mut cols = Vec::new();
    for column in 0..width {
        let k = cols.len();
        let Some(pivot) = (k..mat.len()).find(|i| mat[*i][column] != 0) else {
            continue;
        };
        mat.swap(k, pivot);
        let inv = mod_inv(mat[k][column], prime)?;
        for entry in &mut mat[k] {
            *entry = *entry * inv % prime;
        }
        for i in 0..mat.len() {
            if i == k || mat[i][column] == 0 {
                continue;
            }
            let factor = mat[i][column];
            for j in 0..width {
                mat[i][j] = (mat[i][j] + prime - factor * mat[k][j] % prime) % prime;
            }
        }
        cols.push(column);
        if cols.len() == mat.len() {
            break;
        }
    }
    let free: Vec<usize> = (0..width).filter(|j| !cols.contains(j)).collect();
    let mut kernel = Vec::new();
    for free_column in free {
        let mut vector = vec![0u64; width];
        vector[free_column] = 1;
        for (i, pivot_column) in cols.iter().enumerate() {
            vector[*pivot_column] = (prime - mat[i][free_column]) % prime;
        }
        kernel.push(vector);
    }
    Ok(kernel)
}

fn embed_state(state: &[L1; 6], split: &Split, prime: u64) -> Result<([u64; 6], [u64; 6]), String> {
    let mut x = [0u64; 6];
    let mut xb = [0u64; 6];
    for i in 0..6 {
        x[i] = ext(&state[i], split, prime)?;
        xb[i] = ext(&state[i].conj(), split, prime)?;
        if x[i] == 0 || xb[i] == 0 {
            return Err("a witness coordinate vanished at the split prime".into());
        }
    }
    Ok((x, xb))
}

fn jet_at(
    state: &[L1; 6],
    delta: &Cyc24,
    prime: u64,
    omit_last_clock_class: bool,
) -> Result<JetCertificate, String> {
    let split = specialize(delta, prime)?;
    let (x, xb) = embed_state(state, &split, prime)?;
    let triples = monomials(3);
    if triples.len() != 56 {
        return Err("cubic monomial count is not 56".into());
    }
    let charges = (0..3)
        .map(|charge| {
            triples
                .iter()
                .filter(|mono| mono.iter().copied().sum::<usize>() % 3 == charge)
                .count()
        })
        .collect::<Vec<_>>();
    if charges.as_slice() != [20, 18, 18] {
        return Err(format!("unexpected cubic charges {charges:?}"));
    }
    let pairs: Vec<(usize, usize)> = triples
        .iter()
        .enumerate()
        .flat_map(|(i, left)| {
            triples.iter().enumerate().filter_map(move |(j, right)| {
                let difference = left.iter().copied().sum::<usize>() as i32
                    - right.iter().copied().sum::<usize>() as i32;
                (difference.rem_euclid(3) == 0).then_some((i, j))
            })
        })
        .collect();
    let multiplicities: Vec<[usize; 6]> = triples
        .iter()
        .map(|mono| std::array::from_fn(|s| mono.iter().filter(|v| **v == s).count()))
        .collect();
    let mut classes = Vec::new();
    for a in 0..3 {
        for e in 0..2 {
            for k in 0..2 {
                classes.push((a, e, k));
            }
        }
    }
    if omit_last_clock_class {
        classes.pop();
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut rows = Vec::new();
    for (a, e, k) in classes {
        for b in 0..3 {
            let (y, yb) = vimage(&x, &xb, a, b, e, k, split.zeta, prime)?;
            let key = (normalize(&y, prime)?, normalize(&yb, prime)?);
            if !seen.insert(key) {
                return Err("symmetry image repeated a projective ray".into());
            }
        }
        let (y, yb) = vimage(&x, &xb, a, 0, e, k, split.zeta, prime)?;
        let eval = |coords: &[u64; 6]| -> Vec<u64> {
            triples
                .iter()
                .map(|mono| mono.iter().fold(1u64, |acc, &t| acc * coords[t] % prime))
                .collect()
        };
        let f = eval(&y);
        let fb = eval(&yb);
        let value: Vec<u64> = pairs.iter().map(|(i, j)| fb[*i] * f[*j] % prime).collect();
        rows.push(value.clone());
        for (barred, coords) in [(false, &y), (true, &yb)] {
            for s in 1..6 {
                let inv = mod_inv(coords[s], prime)?;
                rows.push(
                    value
                        .iter()
                        .zip(pairs.iter())
                        .map(|(val, (i, j))| {
                            let mono = if barred { *i } else { *j };
                            val * multiplicities[mono][s] as u64 % prime * inv % prime
                        })
                        .collect(),
                );
            }
        }
    }
    let (rank, minor_determinant) = minor_rank(&rows, prime)?;
    Ok(JetCertificate {
        prime,
        zeta24: split.zeta,
        radical: split.root,
        ray_count: seen.len(),
        rows: rows.len(),
        columns: pairs.len(),
        rank,
        minor_determinant,
    })
}

fn locus_at(
    state: &[L1; 6],
    delta: &Cyc24,
    prime: u64,
    omit_last_cubic_point: bool,
) -> Result<LocusCertificate, String> {
    let split = specialize(delta, prime)?;
    let (x, xb) = embed_state(state, &split, prime)?;
    let mut points = Vec::new();
    for a in 0..3 {
        for b in 0..3 {
            for e in 0..2 {
                for k in 0..2 {
                    points.push(vimage(&x, &xb, a, b, e, k, split.zeta, prime)?.0);
                }
            }
        }
    }
    if omit_last_cubic_point {
        points.pop();
    }
    let mut seen = std::collections::BTreeSet::new();
    for point in &points {
        if point[0] == 0 {
            return Err("cubic evaluation point has a zero pivot".into());
        }
        seen.insert(normalize(point, prime)?);
    }
    let cubics = monomials(3);
    let evaluation: Vec<Vec<u64>> = points
        .iter()
        .map(|point| {
            cubics
                .iter()
                .map(|mono| mono.iter().fold(1u64, |acc, &t| acc * point[t] % prime))
                .collect()
        })
        .collect();
    let (cubic_eval_rank, _) = minor_rank(&evaluation, prime)?;
    let kernel = right_kernel(&evaluation, prime)?;
    let quartics = monomials(4);
    let linears = monomials(1);
    let mut index = std::collections::BTreeMap::new();
    for (i, mono) in quartics.iter().enumerate() {
        index.insert(mono.clone(), i);
    }
    let mut generators = Vec::new();
    for coefficients in &kernel {
        for linear in &linears {
            let mut row = vec![0u64; quartics.len()];
            for (coefficient, cubic) in coefficients.iter().zip(cubics.iter()) {
                if *coefficient == 0 {
                    continue;
                }
                let mut product = linear.clone();
                product.extend(cubic.iter().copied());
                product.sort_unstable();
                let slot = index[&product];
                row[slot] = (row[slot] + coefficient) % prime;
            }
            generators.push(row);
        }
    }
    let (quartic_rank, _) = minor_rank(&generators, prime)?;
    Ok(LocusCertificate {
        prime,
        ray_count: seen.len(),
        cubic_eval_rank,
        vanishing_cubic_dimension: kernel.len(),
        quartic_rank,
        quartic_ambient: quartics.len(),
    })
}

/// Recompute the jet and the cubic/quartic locus at both split primes.
///
/// `accepted` requires 36 rays, a 132-by-1,048 jet of rank 132, cubic
/// evaluation rank 36, a 20-dimensional space of vanishing cubics, and
/// quartic rank 90 inside the 126 monomials of degree four. The exact witness
/// and its radicand must match the deposited coefficients before reduction.
pub fn certify_center_locus(options: CenterCheckOptions) -> Result<CenterReport, String> {
    let state = witness_state(i64::from(options.alter_first_coordinate));
    certify_candidate(
        &state,
        options.omit_last_clock_class,
        options.omit_last_cubic_point,
    )
}

fn certify_candidate(
    state: &[L1; 6],
    omit_clock: bool,
    omit_point: bool,
) -> Result<CenterReport, String> {
    let delta = witness_delta();
    let mut jets = Vec::new();
    let mut loci = Vec::new();
    for prime in SPLIT_PRIMES {
        jets.push(jet_at(state, &delta, prime, omit_clock)?);
        loci.push(locus_at(state, &delta, prime, omit_point)?);
    }
    let ranks_match = jets.iter().all(|jet| {
        jet.ray_count == 36
            && jet.rows == CLOCK_CLASSES * JET_ROWS_PER_CLASS
            && jet.columns == 1048
            && jet.rank == 132
    }) && loci.iter().all(|locus| {
        locus.ray_count == 36
            && locus.cubic_eval_rank == 36
            && locus.vanishing_cubic_dimension == 20
            && locus.quartic_rank == 90
            && locus.quartic_ambient == 126
    });
    let kernel_dimension = if jets
        .iter()
        .all(|jet| jet.columns == 1048 && jet.rank == 132)
    {
        Some(1048 - 132)
    } else {
        None
    };
    Ok(CenterReport {
        jets,
        loci,
        kernel_dimension,
        accepted: matches_deposit(&delta, state) && ranks_match && kernel_dimension == Some(916),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::read::DeflateDecoder;
    use sha2::{Digest, Sha256};
    use std::io::Read;
    use std::path::PathBuf;

    fn zip_member_sha256(bytes: &[u8], name: &str) -> Result<String, String> {
        let mut cursor = 0usize;
        while cursor + 30 <= bytes.len() && &bytes[cursor..cursor + 4] == b"PK\x03\x04" {
            let flags = u16::from_le_bytes([bytes[cursor + 6], bytes[cursor + 7]]);
            let method = u16::from_le_bytes([bytes[cursor + 8], bytes[cursor + 9]]);
            let compressed =
                u32::from_le_bytes(bytes[cursor + 18..cursor + 22].try_into().unwrap()) as usize;
            let name_len = u16::from_le_bytes([bytes[cursor + 26], bytes[cursor + 27]]) as usize;
            let extra_len = u16::from_le_bytes([bytes[cursor + 28], bytes[cursor + 29]]) as usize;
            let name_start = cursor + 30;
            let data_start = name_start + name_len + extra_len;
            let member = std::str::from_utf8(&bytes[name_start..name_start + name_len])
                .map_err(|_| "zip name is not utf-8")?;
            if flags & 0x0008 != 0 {
                return Err("zip data descriptors are not read".into());
            }
            let data_end = data_start + compressed;
            if data_end > bytes.len() {
                return Err("zip member exceeds the archive".into());
            }
            if member == name {
                let raw = match method {
                    0 => bytes[data_start..data_end].to_vec(),
                    8 => {
                        let mut decoder = DeflateDecoder::new(&bytes[data_start..data_end]);
                        let mut inflated = Vec::new();
                        decoder
                            .read_to_end(&mut inflated)
                            .map_err(|err| err.to_string())?;
                        inflated
                    }
                    other => return Err(format!("unsupported zip method {other}")),
                };
                let mut hasher = Sha256::new();
                hasher.update(&raw);
                return Ok(format!("{:x}", hasher.finalize()));
            }
            cursor = data_end;
        }
        Err(format!("missing zip member {name}"))
    }

    #[test]
    fn deposited_witness_member_has_the_recorded_digest() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../kits/one-equator-three-axes/proofs/T1-center-proof.zip");
        let bytes =
            std::fs::read(&path).unwrap_or_else(|err| panic!("read {}: {err}", path.display()));
        let digest =
            zip_member_sha256(&bytes, "input/mub6_t1_exact_attainment.py").expect("member");
        assert_eq!(digest, WITNESS_MEMBER_SHA256);
    }

    #[test]
    fn center_jet_and_locus_match_the_december_ranks() {
        let report = certify_center_locus(CenterCheckOptions::default()).expect("certificate");
        assert!(report.accepted);
        assert_eq!(report.kernel_dimension, Some(916));
        assert_eq!(
            report.jets[0],
            JetCertificate {
                prime: 1009,
                zeta24: 169,
                radical: 401,
                ray_count: 36,
                rows: 132,
                columns: 1048,
                rank: 132,
                minor_determinant: 620,
            }
        );
        assert_eq!(
            report.jets[1],
            JetCertificate {
                prime: 1033,
                zeta24: 135,
                radical: 375,
                ray_count: 36,
                rows: 132,
                columns: 1048,
                rank: 132,
                minor_determinant: 503,
            }
        );
        for locus in &report.loci {
            assert_eq!(locus.cubic_eval_rank, 36);
            assert_eq!(locus.vanishing_cubic_dimension, 20);
            assert_eq!(locus.quartic_rank, 90);
            assert_eq!(locus.quartic_ambient, 126);
        }
    }

    #[test]
    fn residue_preserving_edit_fails_the_exact_check() {
        let clean = certify_center_locus(CenterCheckOptions::default()).unwrap();
        let changed = certify_candidate(&witness_state(1009 * 1033), false, false).unwrap();
        assert_eq!(clean.jets, changed.jets);
        assert_eq!(clean.loci, changed.loci);
        assert!(!changed.accepted);
    }

    #[test]
    fn selected_minor_uses_original_row_order() {
        assert_eq!(
            minor_rank(&[vec![0, 1], vec![1, 0]], 1009).unwrap(),
            (2, 1008)
        );
        assert_eq!(minor_rank(&[vec![0, 0], vec![2, 0]], 1009).unwrap(), (1, 2));
    }

    #[test]
    fn a_missing_clock_class_or_an_altered_coordinate_is_rejected() {
        let missing = certify_center_locus(CenterCheckOptions {
            omit_last_clock_class: true,
            ..CenterCheckOptions::default()
        })
        .expect("control");
        assert!(!missing.accepted);
        assert!(missing.kernel_dimension.is_none());
        assert_eq!(missing.jets[0].ray_count, 33);
        assert_eq!(missing.jets[0].rows, 121);

        let altered = certify_center_locus(CenterCheckOptions {
            alter_first_coordinate: true,
            ..CenterCheckOptions::default()
        })
        .expect("control");
        assert!(!altered.accepted);
        assert_eq!(altered.jets[0].minor_determinant, 484);
        assert_eq!(altered.jets[1].minor_determinant, 584);

        let short_orbit = certify_center_locus(CenterCheckOptions {
            omit_last_cubic_point: true,
            ..CenterCheckOptions::default()
        })
        .expect("control");
        assert!(!short_orbit.accepted);
        assert_eq!(short_orbit.loci[0].ray_count, 35);
        assert!(short_orbit.loci[0].cubic_eval_rank < 36);
    }
}
