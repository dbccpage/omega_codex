//! Sovereign zero-float exact verification of Noah Erlwein's quaternionic MUB(6)
//! obstruction kits (`fixed-pair`, `regular`, `pairs`, `circles`) and Target B2
//! (certified closed nonzero-length rational intervals on the equal-sign curve `v = iu`).
//!
//! Every acceptance bound uses exact `BigInt` / `BigRational` / `i128` arithmetic
//! with zero floating-point types or operations anywhere in the module tree.
//!
//! AuthorityEffect: None.

#[path = "circles.rs"]
pub mod circles;
#[path = "circles_compact_cover.rs"]
pub mod circles_compact_cover;
#[path = "fixed_pair.rs"]
pub mod fixed_pair;
#[path = "pairs.rs"]
pub mod pairs;
#[path = "pluecker_kernel.rs"]
pub(crate) mod pluecker_kernel;
#[path = "regular.rs"]
pub mod regular;

#[cfg(test)]
use std::path::PathBuf;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::archive_io::{div_ceil_bigint, div_floor_bigint};

/// Mandatory authority effect tag on every public report struct.
pub const AUTHORITY_EFFECT_NONE: &str = "None";

/// Canonical `10^14` center coordinate denominator across Noah's kits.
pub const CENTER_SCALE_I64: i64 = 100_000_000_000_000;

/// Format an exact rational strictly as `"num/den"`.
pub(crate) fn format_ratio(r: &BigRational) -> String {
    format!("{}/{}", r.numer(), r.denom())
}

/// Format an exact rational ceiling at `10^places` as `"whole.frac"` (matching `check_pair.py`).
pub(crate) fn format_decimal_upper(val: &BigRational, places: usize) -> String {
    let ten_pow = pow10_bigint(places);
    let scaled_num = val.numer() * &ten_pow;
    let ceil_num = div_ceil_bigint(&scaled_num, val.denom());
    let neg = ceil_num.is_negative();
    let mag = ceil_num.abs();
    let whole = &mag / &ten_pow;
    let part = &mag % &ten_pow;
    let prefix = if neg { "-" } else { "" };
    format!("{prefix}{whole}.{part:0>width$}", width = places)
}

/// Compute `10^exp` as an exact `BigInt`.
pub(crate) fn pow10_bigint(exp: usize) -> BigInt {
    BigInt::from(10u32).pow(exp as u32)
}

/// Exact rational ceiling rounded up to denominator `den > 0`: `ceil(val * den) / den`.
pub(crate) fn ceil_rational_at(val: &BigRational, den: &BigInt) -> BigRational {
    let scaled_num = val.numer() * den;
    let ceil_num = div_ceil_bigint(&scaled_num, val.denom());
    BigRational::new(ceil_num, den.clone())
}

/// Euclidean GCD of two `BigInt` values (non-negative).
pub(crate) fn gcd_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    let mut x = a.abs();
    let mut y = b.abs();
    while !y.is_zero() {
        let r = &x % &y;
        x = y;
        y = r;
    }
    x
}

/// Exact LCM of two positive `BigInt` values.
pub(crate) fn lcm_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::zero();
    }
    let g = gcd_bigint(a, b);
    (a.abs() / g) * b.abs()
}

/// Exact round-half-to-even of a `BigRational`, matching Python's `round(Fraction)`.
pub(crate) fn round_half_even_rational(r: &BigRational) -> BigInt {
    let num = r.numer();
    let den = r.denom();
    let q = div_floor_bigint(num, den);
    let rem = num - &q * den;
    let two_rem = &rem << 1;
    if two_rem < *den {
        q
    } else if two_rem > *den {
        q + BigInt::one()
    } else if (&q % BigInt::from(2)).is_zero() {
        q
    } else {
        q + BigInt::one()
    }
}

/// Fraction-free Bareiss Gauss-Jordan inversion of an `n x n` `BigInt` matrix.
///
/// Returns `(det, adj)` with `det > 0` and `adj * mat == det * I_n`, explicitly
/// verifying every exact division remainder is zero and checking `adj * mat == det * I_n`.
pub(crate) fn bareiss_invert_bigint_matrix(
    mat: &[Vec<BigInt>],
) -> Result<(BigInt, Vec<Vec<BigInt>>), String> {
    let n = mat.len();
    if n == 0 || mat.iter().any(|row| row.len() != n) {
        return Err("bareiss_invert_bigint_matrix requires a nonempty square matrix".to_string());
    }
    let mut aug: Vec<Vec<BigInt>> = Vec::with_capacity(n);
    for (i, row) in mat.iter().enumerate() {
        let mut r = Vec::with_capacity(2 * n);
        r.extend(row.iter().cloned());
        for j in 0..n {
            r.push(if i == j { BigInt::one() } else { BigInt::zero() });
        }
        aug.push(r);
    }

    let mut prev_piv = BigInt::one();
    for k in 0..n {
        let pivot_row = (k..n)
            .find(|&i| !aug[i][k].is_zero())
            .ok_or_else(|| format!("singular matrix at Bareiss column {k}"))?;
        if pivot_row != k {
            aug.swap(k, pivot_row);
        }
        let piv = aug[k][k].clone();
        for i in 0..n {
            if i == k {
                continue;
            }
            let aik = aug[i][k].clone();
            let mut next_row = vec![BigInt::zero(); 2 * n];
            for j in 0..(2 * n) {
                if j < k {
                    // Already diagonalized in columns 0..k.
                    if i < k && j == i {
                        next_row[j] = piv.clone();
                    }
                } else if j == k {
                    next_row[j] = BigInt::zero();
                } else {
                    let num = &piv * &aug[i][j] - &aik * &aug[k][j];
                    if k == 0 {
                        next_row[j] = num;
                    } else {
                        let q = &num / &prev_piv;
                        let r = &num % &prev_piv;
                        if !r.is_zero() {
                            return Err(format!(
                                "Bareiss exact-division failure at step {k}, entry ({i}, {j})"
                            ));
                        }
                        next_row[j] = q;
                    }
                }
            }
            aug[i] = next_row;
        }
        prev_piv = piv;
    }

    let mut det = prev_piv;
    let mut adj: Vec<Vec<BigInt>> = (0..n).map(|i| aug[i][n..2 * n].to_vec()).collect();
    if det.is_zero() {
        return Err("zero determinant after Bareiss elimination".to_string());
    }
    if det.is_negative() {
        det = -det;
        for row in &mut adj {
            for val in row.iter_mut() {
                *val = -&*val;
            }
        }
    }

    // Self-certify adj * mat == det * I_n.
    for i in 0..n {
        for j in 0..n {
            let mut acc = BigInt::zero();
            for k in 0..n {
                acc += &adj[i][k] * &mat[k][j];
            }
            let expected = if i == j { det.clone() } else { BigInt::zero() };
            if acc != expected {
                return Err(format!(
                    "Bareiss adjugate verification failed at ({i}, {j})"
                ));
            }
        }
    }

    Ok((det, adj))
}

/// Exact rational enclosure of `(a + b * sqrt(3)) / den` using `root_lo = floor(sqrt(3) * root_scale)`.
pub(crate) fn sqrt3_interval(
    a: &BigInt,
    b: &BigInt,
    den: &BigInt,
    root_scale: &BigInt,
    root_lo: &BigInt,
) -> (BigRational, BigRational) {
    let first = a * root_scale + b * root_lo;
    let second = &first + b;
    let total_den = root_scale * den;
    if first <= second {
        (
            BigRational::new(first, total_den.clone()),
            BigRational::new(second, total_den),
        )
    } else {
        (
            BigRational::new(second, total_den.clone()),
            BigRational::new(first, total_den),
        )
    }
}

// ---------------------------------------------------------------------------
// Shared exact Krawczyk contraction for the 20-equation quaternionic quartet
// ---------------------------------------------------------------------------

/// Result of exact zero-float Krawczyk contraction on a 20-integer center box.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct KrawczykResult {
    pub inverse_norm: BigRational,
    pub jacobian_error: BigRational,
    pub residual_bound: BigRational,
    pub contraction: BigRational,
    pub displacement: BigRational,
    pub image_radius: BigRational,
}

type ZSqrt3 = (i64, i64);
type QZSqrt3 = [ZSqrt3; 4];

fn z3_neg(x: ZSqrt3) -> ZSqrt3 {
    (-x.0, -x.1)
}

fn conjugate_left_matrix(q: QZSqrt3) -> [[(i128, i128); 4]; 4] {
    let widen = |x: ZSqrt3| -> (i128, i128) { (i128::from(x.0), i128::from(x.1)) };
    let neg128 = |x: (i128, i128)| -> (i128, i128) { (-x.0, -x.1) };
    let [a, b, c, d] = [widen(q[0]), widen(q[1]), widen(q[2]), widen(q[3])];
    [
        [a, b, c, d],
        [neg128(b), a, d, neg128(c)],
        [neg128(c), neg128(d), a, b],
        [neg128(d), c, neg128(b), a],
    ]
}

/// Construct the 20 exact `(column, target)` constraints of `verify_mub6_unbiased_pair.py`.
pub(crate) fn quartet_constraints_zsqrt3() -> Vec<([QZSqrt3; 6], i64)> {
    const Z0: ZSqrt3 = (0, 0);
    const Z1: ZSqrt3 = (1, 0);
    const Q0: QZSqrt3 = [Z0, Z0, Z0, Z0];
    let mut out = Vec::with_capacity(20);
    for index in 1..6 {
        let mut col = [Q0; 6];
        col[index] = [Z1, Z0, Z0, Z0];
        out.push((col, 1));
    }
    let omega_table: [(ZSqrt3, ZSqrt3); 3] = [((2, 0), Z0), ((-1, 0), (0, 1)), ((-1, 0), (0, -1))];
    for t in 0..3 {
        for c in 0..3 {
            for &sign in &[1i64, -1i64] {
                if c == 2 && sign == -1 {
                    continue;
                }
                let mut col = [Q0; 6];
                for r in 0..3 {
                    let exp = (r * c + t * r * r) % 3;
                    let (a, b) = omega_table[exp];
                    let w = [a, b, Z0, Z0];
                    let right = match t {
                        0 => w,
                        1 => [z3_neg(b), a, Z0, Z0],
                        2 => [Z0, Z0, a, b],
                        _ => unreachable!(),
                    };
                    let signed_right = if sign == 1 {
                        right
                    } else {
                        [
                            z3_neg(right[0]),
                            z3_neg(right[1]),
                            z3_neg(right[2]),
                            z3_neg(right[3]),
                        ]
                    };
                    col[2 * r] = w;
                    col[2 * r + 1] = signed_right;
                }
                out.push((col, 24));
            }
        }
    }
    out
}

/// Run exact zero-float Bareiss Krawczyk contraction for a single 20-coordinate center.
///
/// Mirrors `verify_mub6_unbiased_pair.py` and `certify_graph.py` identically.
pub(crate) fn krawczyk_contract_center(
    center: &[i64; 20],
    scale: i64,
    radius: &BigRational,
    constraints: &[([QZSqrt3; 6], i64)],
    root_scale: &BigInt,
    root_lo: &BigInt,
) -> Result<KrawczykResult, String> {
    if constraints.len() != 20 {
        return Err(format!(
            "expected 20 Krawczyk constraints, got {}",
            constraints.len()
        ));
    }
    if scale <= 0 {
        return Err(format!(
            "InvalidParameter: krawczyk_contract_center scale must be positive, got {scale}"
        ));
    }
    if radius.is_negative() {
        return Err(format!(
            "InvalidParameter: krawczyk_contract_center radius must be non-negative, got {}",
            format_ratio(radius)
        ));
    }
    if !root_scale.is_positive() {
        return Err(format!(
            "InvalidParameter: krawczyk_contract_center root_scale must be positive, got {root_scale}"
        ));
    }
    let scale_bi = BigInt::from(scale);
    let scale_sq_bi = &scale_bi * &scale_bi;
    let one_bi = BigInt::one();
    let two_rat = BigRational::from_integer(BigInt::from(2));
    let neg_two_rat = -two_rat.clone();
    let half_million = BigRational::from_integer(BigInt::from(500_000));
    let million_bi = BigInt::from(1_000_000);

    let mut coords = [0i128; 24];
    coords[0] = i128::from(scale);
    for (idx, &v) in center.iter().enumerate() {
        coords[4 + idx] = i128::from(v);
    }

    let mut int_matrix: Vec<Vec<BigInt>> = Vec::with_capacity(20);
    let mut residual_bound = BigRational::zero();
    let mut jacobian_error = BigRational::zero();

    for (col, target) in constraints {
        let blocks: Vec<[[(i128, i128); 4]; 4]> =
            col.iter().map(|&q| conjugate_left_matrix(q)).collect();
        let mut fa = -BigInt::from(*target) * &scale_sq_bi;
        let mut fb = BigInt::zero();
        let mut jac: Vec<(BigInt, BigInt)> = vec![(BigInt::zero(), BigInt::zero()); 20];

        for comp in 0..4 {
            let mut row = [(0i128, 0i128); 24];
            for (b_idx, blk) in blocks.iter().enumerate() {
                for k in 0..4 {
                    row[4 * b_idx + k] = blk[comp][k];
                }
            }
            for &(a, b) in &row {
                let (lo, hi) = sqrt3_interval(
                    &BigInt::from(a),
                    &BigInt::from(b),
                    &one_bi,
                    root_scale,
                    root_lo,
                );
                if lo < neg_two_rat || hi > two_rat {
                    return Err("linear coefficient exceeds Hessian constant 2".to_string());
                }
            }
            let mut u_i128 = 0i128;
            let mut v_i128 = 0i128;
            for (k, &(a, b)) in row.iter().enumerate() {
                u_i128 = u_i128
                    .checked_add(
                        coords[k]
                            .checked_mul(a)
                            .ok_or("Overflow: i128 overflow in Krawczyk u")?,
                    )
                    .ok_or("Overflow: i128 overflow in Krawczyk u sum")?;
                v_i128 = v_i128
                    .checked_add(
                        coords[k]
                            .checked_mul(b)
                            .ok_or("Overflow: i128 overflow in Krawczyk v")?,
                    )
                    .ok_or("Overflow: i128 overflow in Krawczyk v sum")?;
            }
            let u = BigInt::from(u_i128);
            let v = BigInt::from(v_i128);
            fa += &u * &u + BigInt::from(3) * &v * &v;
            fb += BigInt::from(2) * &u * &v;
            for (j, &(a, b)) in row[4..].iter().enumerate() {
                let a_bi = BigInt::from(a);
                let b_bi = BigInt::from(b);
                jac[j].0 += BigInt::from(2) * (&u * &a_bi + BigInt::from(3) * &v * &b_bi);
                jac[j].1 += BigInt::from(2) * (&u * &b_bi + &v * &a_bi);
            }
        }

        let (res_lo, res_hi) = sqrt3_interval(&fa, &fb, &scale_sq_bi, root_scale, root_lo);
        let res_mag = res_lo.abs().max(res_hi.abs());
        if res_mag > residual_bound {
            residual_bound = res_mag;
        }

        let mut int_row = Vec::with_capacity(20);
        let mut row_err = BigRational::zero();
        for (ja, jb) in &jac {
            let (lo, hi) = sqrt3_interval(ja, jb, &scale_bi, root_scale, root_lo);
            let mid_scaled = (&lo + &hi) * &half_million;
            let rounded_int = round_half_even_rational(&mid_scaled);
            let approx = BigRational::new(rounded_int.clone(), million_bi.clone());
            let d1 = (&lo - &approx).abs();
            let d2 = (&hi - &approx).abs();
            row_err += d1.max(d2);
            int_row.push(rounded_int);
        }
        if row_err > jacobian_error {
            jacobian_error = row_err;
        }
        int_matrix.push(int_row);
    }

    let (det, adj) = bareiss_invert_bigint_matrix(&int_matrix)?;
    let mut max_row_abs_sum = BigInt::zero();
    for row in &adj {
        let s: BigInt = row.iter().map(|v| v.abs()).sum();
        if s > max_row_abs_sum {
            max_row_abs_sum = s;
        }
    }
    let inverse_norm = BigRational::new(&million_bi * max_row_abs_sum, det);
    let hessian_const = BigRational::from_integer(BigInt::from(2 * 4 * 4 * 20 * 20)); // 12800
    let derivative_change = hessian_const * radius;
    let contraction = &inverse_norm * (&jacobian_error + derivative_change);
    let displacement = &inverse_norm * &residual_bound;
    let image_radius = &displacement + &contraction * radius;

    let one_rat = BigRational::one();
    if contraction >= one_rat || image_radius >= *radius {
        return Err(format!(
            "Krawczyk contraction failed: contraction={}, image_radius={}, radius={}",
            format_ratio(&contraction),
            format_ratio(&image_radius),
            format_ratio(radius)
        ));
    }

    Ok(KrawczykResult {
        inverse_norm,
        jacobian_error,
        residual_bound,
        contraction,
        displacement,
        image_radius,
    })
}

/// Exact integer Hamilton inner product numerator `sum_{m=0}^5 conj(left[m]) * right[m]`
/// for unnormalized scaled vectors with `q_0 = (scale, 0, 0, 0)`.
pub(crate) fn inner_numerator_center(
    left: &[i64; 20],
    right: &[i64; 20],
    scale: i64,
) -> Result<[i128; 4], String> {
    let s = i128::from(scale);
    let mut ans = [
        s.checked_mul(s)
            .ok_or("Overflow: i128 overflow in inner_numerator_center s*s")?,
        0,
        0,
        0,
    ];
    for m in 0..5 {
        let off = 4 * m;
        let a = i128::from(left[off]);
        let b = i128::from(left[off + 1]);
        let c = i128::from(left[off + 2]);
        let d = i128::from(left[off + 3]);
        let e = i128::from(right[off]);
        let f = i128::from(right[off + 1]);
        let g = i128::from(right[off + 2]);
        let h = i128::from(right[off + 3]);
        let cmul = |x: i128, y: i128| {
            x.checked_mul(y)
                .ok_or("Overflow: i128 mul in inner_numerator_center")
        };
        let cadd = |x: i128, y: i128| {
            x.checked_add(y)
                .ok_or("Overflow: i128 add in inner_numerator_center")
        };
        let csub = |x: i128, y: i128| {
            x.checked_sub(y)
                .ok_or("Overflow: i128 sub in inner_numerator_center")
        };
        let t0 = cadd(cadd(cmul(a, e)?, cmul(b, f)?)?, cadd(cmul(c, g)?, cmul(d, h)?)?)?;
        let t1 = cadd(csub(csub(cmul(a, f)?, cmul(b, e)?)?, cmul(c, h)?)?, cmul(d, g)?)?;
        let t2 = csub(csub(cadd(cmul(a, g)?, cmul(b, h)?)?, cmul(c, e)?)?, cmul(d, f)?)?;
        let t3 = csub(cadd(csub(cmul(a, h)?, cmul(b, g)?)?, cmul(c, f)?)?, cmul(d, e)?)?;
        ans[0] = ans[0]
            .checked_add(t0)
            .ok_or("Overflow: i128 add in inner_numerator_center ans[0]")?;
        ans[1] = ans[1]
            .checked_add(t1)
            .ok_or("Overflow: i128 add in inner_numerator_center ans[1]")?;
        ans[2] = ans[2]
            .checked_add(t2)
            .ok_or("Overflow: i128 add in inner_numerator_center ans[2]")?;
        ans[3] = ans[3]
            .checked_add(t3)
            .ok_or("Overflow: i128 add in inner_numerator_center ans[3]")?;
    }
    Ok(ans)
}

/// Exact upper orthogonality graph screen over all unordered pairs of centers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct UpperGraphScreen {
    pub unordered_pairs_tested: usize,
    pub candidate_edges: Vec<(usize, usize)>,
    pub triangles: usize,
    pub minimum_separated_component_num: i128,
    pub minimum_separated_component: BigRational,
}

pub(crate) fn screen_upper_graph(
    centers: &[[i64; 20]],
    scale: i64,
    radius: &BigRational,
    overlap_error_inv: i128,
) -> Result<UpperGraphScreen, String> {
    if scale <= 0 {
        return Err(format!(
            "InvalidParameter: screen_upper_graph scale must be positive, got {scale}"
        ));
    }
    if radius.is_negative() {
        return Err(format!(
            "InvalidParameter: screen_upper_graph radius must be non-negative, got {}",
            format_ratio(radius)
        ));
    }
    if overlap_error_inv <= 0 {
        return Err(format!(
            "InvalidParameter: screen_upper_graph overlap_error_inv must be positive, got {overlap_error_inv}"
        ));
    }

    let n = centers.len();
    // Pairwise box disjointness: max_k |a_k - b_k| > 2 * radius * scale.
    let two_rad_scale_rat =
        BigRational::from_integer(BigInt::from(2) * BigInt::from(scale)) * radius;
    for i in 0..n {
        for j in (i + 1)..n {
            let max_diff = (0..20)
                .map(|k| (i128::from(centers[i][k]) - i128::from(centers[j][k])).unsigned_abs())
                .max()
                .unwrap_or(0);
            if BigRational::from_integer(BigInt::from(max_diff)) <= two_rad_scale_rat {
                return Err(format!(
                    "boxes ({i}, {j}) are not strictly disjoint (max_diff={max_diff})"
                ));
            }
        }
    }

    // Verify 4*r + 4*r^2 < 1 / overlap_error_inv (for standard screen overlap_error_inv = 10^8).
    let four = BigRational::from_integer(BigInt::from(4));
    let overlap_err = &four * radius + &four * radius * radius;
    let err_cap = BigRational::new(BigInt::one(), BigInt::from(overlap_error_inv));
    if overlap_err >= err_cap {
        return Err(format!(
            "box overlap error {} is not strictly below {}",
            format_ratio(&overlap_err),
            format_ratio(&err_cap)
        ));
    }

    let scale_i128 = i128::from(scale);
    let rhs_bi = BigInt::from(6) * BigInt::from(scale_i128) * BigInt::from(scale_i128);
    let inv_bi = BigInt::from(overlap_error_inv);

    let mut adj: Vec<Vec<bool>> = vec![vec![false; n]; n];
    let mut candidate_edges = Vec::new();
    let mut min_sep: Option<i128> = None;

    for i in 0..n {
        for j in (i + 1)..n {
            let comp = inner_numerator_center(&centers[i], &centers[j], scale)?;
            let mut m: i128 = 0;
            for &v in &comp {
                let av = v.checked_abs().ok_or_else(|| {
                    "Overflow: i128::MIN in screen_upper_graph".to_string()
                })?;
                if av > m {
                    m = av;
                }
            }
            if BigInt::from(m) * &inv_bi <= rhs_bi {
                adj[i][j] = true;
                adj[j][i] = true;
                candidate_edges.push((i, j));
            } else {
                min_sep = Some(match min_sep {
                    None => m,
                    Some(prev) => prev.min(m),
                });
            }
        }
    }

    let mut triangles = 0usize;
    for &(i, j) in &candidate_edges {
        for k in (j + 1)..n {
            if adj[i][k] && adj[j][k] {
                triangles += 1;
            }
        }
    }

    let min_sep_val = min_sep.ok_or("no separated center pairs found")?;
    let min_sep_rat = BigRational::new(BigInt::from(min_sep_val), rhs_bi);

    Ok(UpperGraphScreen {
        unordered_pairs_tested: n * (n.saturating_sub(1)) / 2,
        candidate_edges,
        triangles,
        minimum_separated_component_num: min_sep_val,
        minimum_separated_component: min_sep_rat,
    })
}

// ---------------------------------------------------------------------------
// Exact cyclotomic ring Z[zeta_24] = Z[T] / (T^8 - T^4 + 1)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Z24Int(pub [i64; 8]);

impl Z24Int {
    pub const ZERO: Self = Self([0; 8]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0]);
    pub const T: Self = Self([0, 1, 0, 0, 0, 0, 0, 0]);

    pub fn is_zero(self) -> bool {
        self.0 == [0; 8]
    }

    pub fn add(self, other: Self) -> Result<Self, String> {
        let mut out = [0i64; 8];
        for i in 0..8 {
            out[i] = self.0[i]
                .checked_add(other.0[i])
                .ok_or("i64 overflow in Z24Int::add")?;
        }
        Ok(Self(out))
    }

    pub fn neg(self) -> Result<Self, String> {
        let mut out = [0i64; 8];
        for i in 0..8 {
            out[i] = self.0[i]
                .checked_neg()
                .ok_or("i64 overflow in Z24Int::neg")?;
        }
        Ok(Self(out))
    }

    pub fn sub(self, other: Self) -> Result<Self, String> {
        self.add(other.neg()?)
    }

    pub fn scale(self, c: i64) -> Result<Self, String> {
        let mut out = [0i64; 8];
        for i in 0..8 {
            out[i] = self.0[i]
                .checked_mul(c)
                .ok_or("i64 overflow in Z24Int::scale")?;
        }
        Ok(Self(out))
    }

    pub fn mul(self, other: Self) -> Result<Self, String> {
        let mut c = [0i128; 15];
        for i in 0..8 {
            let x = i128::from(self.0[i]);
            if x == 0 {
                continue;
            }
            for j in 0..8 {
                c[i + j] = c[i + j]
                    .checked_add(x * i128::from(other.0[j]))
                    .ok_or("i128 overflow in Z24Int::mul")?;
            }
        }
        for i in (8..=14).rev() {
            let v = c[i];
            c[i - 4] = c[i - 4]
                .checked_add(v)
                .ok_or("i128 overflow in Z24Int::mul reduction")?;
            c[i - 8] = c[i - 8]
                .checked_sub(v)
                .ok_or("i128 overflow in Z24Int::mul reduction")?;
        }
        let mut out = [0i64; 8];
        for i in 0..8 {
            out[i] = i64::try_from(c[i]).map_err(|_| "i64 overflow in Z24Int::mul output")?;
        }
        Ok(Self(out))
    }

    pub fn powers() -> Result<[Self; 24], String> {
        let mut p = [Self::ZERO; 24];
        p[0] = Self::ONE;
        for k in 1..24 {
            p[k] = p[k - 1].mul(Self::T)?;
        }
        if p[23].mul(Self::T)? != Self::ONE {
            return Err("Z24Int T^24 != 1".to_string());
        }
        Ok(p)
    }

    pub fn conj(self, powers: &[Self; 24]) -> Result<Self, String> {
        let mut acc = Self::ZERO;
        for i in 0..8 {
            if self.0[i] != 0 {
                let idx = (24 - i) % 24;
                acc = acc.add(powers[idx].scale(self.0[i])?)?;
            }
        }
        Ok(acc)
    }

    pub fn as_integer(self) -> Result<i64, String> {
        if self.0[1..].iter().any(|&v| v != 0) {
            return Err(format!("expected rational integer in Z24Int, got {:?}", self.0));
        }
        Ok(self.0[0])
    }
}

/// Quaternion `a + b j` with entries in `Z[zeta_24]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct QuatZ24(pub Z24Int, pub Z24Int);

impl QuatZ24 {
    pub const ZERO: Self = Self(Z24Int::ZERO, Z24Int::ZERO);

    pub fn left_mul(a: Z24Int, q: Self) -> Result<Self, String> {
        Ok(Self(a.mul(q.0)?, a.mul(q.1)?))
    }

    pub fn bar(self, powers: &[Z24Int; 24]) -> Result<Self, String> {
        Ok(Self(self.0.conj(powers)?, self.1.neg()?))
    }

    pub fn add(self, other: Self) -> Result<Self, String> {
        Ok(Self(self.0.add(other.0)?, self.1.add(other.1)?))
    }

    pub fn mul(self, other: Self, powers: &[Z24Int; 24]) -> Result<Self, String> {
        let (a, b) = (self.0, self.1);
        let (c, d) = (other.0, other.1);
        let r0 = a.mul(c)?.sub(b.mul(d.conj(powers)?)?)?;
        let r1 = a.mul(d)?.add(b.mul(c.conj(powers)?)?)?;
        Ok(Self(r0, r1))
    }

    pub fn real_part(self, powers: &[Z24Int; 24]) -> Result<Z24Int, String> {
        let twice = self.0.add(self.0.conj(powers)?)?;
        let mut out = [0i64; 8];
        for i in 0..8 {
            if twice.0[i] % 2 != 0 {
                return Err("odd coefficient in QuatZ24::real_part".to_string());
            }
            out[i] = twice.0[i] / 2;
        }
        Ok(Z24Int(out))
    }

    pub fn dot(self, other: Self, powers: &[Z24Int; 24]) -> Result<Z24Int, String> {
        self.bar(powers)?.mul(other, powers)?.real_part(powers)
    }
}

// ---------------------------------------------------------------------------
// Shared fixed-scale 10^24 exact outward interval arithmetic (Box24)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Box24 {
    pub lo: BigInt,
    pub hi: BigInt,
}

impl Box24 {
    pub fn scale() -> BigInt {
        pow10_bigint(24)
    }

    pub fn scale_sq() -> BigInt {
        pow10_bigint(48)
    }

    pub fn raw(lo: BigInt, hi: BigInt) -> Result<Self, String> {
        if lo > hi {
            return Err(format!("invalid Box24 interval: {lo} > {hi}"));
        }
        Ok(Self { lo, hi })
    }

    pub fn from_int(v: i64) -> Self {
        let x = BigInt::from(v) * Self::scale();
        Self { lo: x.clone(), hi: x }
    }

    pub fn from_rational(r: &BigRational) -> Result<Self, String> {
        let s = Self::scale();
        let num = r.numer() * &s;
        let lo = div_floor_bigint(&num, r.denom());
        let hi = div_ceil_bigint(&num, r.denom());
        Self::raw(lo, hi)
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            lo: &self.lo + &other.lo,
            hi: &self.hi + &other.hi,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        let s = Self::scale();
        let p0 = &self.lo * &other.lo;
        let p1 = &self.lo * &other.hi;
        let p2 = &self.hi * &other.lo;
        let p3 = &self.hi * &other.hi;
        let min_p = p0.clone().min(p1.clone()).min(p2.clone()).min(p3.clone());
        let max_p = p0.max(p1).max(p2).max(p3);
        Self {
            lo: div_floor_bigint(&min_p, &s),
            hi: div_ceil_bigint(&max_p, &s),
        }
    }

    pub fn reciprocal(&self) -> Result<Self, String> {
        if !self.lo.is_positive() {
            return Err(format!("Box24::reciprocal requires lo > 0, got {}", self.lo));
        }
        let s2 = Self::scale_sq();
        Ok(Self {
            lo: div_floor_bigint(&s2, &self.hi),
            hi: div_ceil_bigint(&s2, &self.lo),
        })
    }

    pub fn sqrt(&self) -> Result<Self, String> {
        if self.lo.is_negative() {
            return Err(format!("Box24::sqrt requires lo >= 0, got {}", self.lo));
        }
        let s = Self::scale();
        let lo = (&self.lo * &s).sqrt();
        let hi = (&self.hi * &s).sqrt() + BigInt::one();
        Ok(Self { lo, hi })
    }

    /// Distance from zero (`max(lo, -hi, 0)` in `1/10^24` units).
    pub fn dist_zero(&self) -> BigInt {
        let zero = BigInt::zero();
        self.lo.clone().max(-&self.hi).max(zero)
    }

    pub fn unreduced_endpoints(&self) -> [String; 2] {
        let s = Self::scale();
        [format!("{}/{}", self.lo, s), format!("{}/{}", self.hi, s)]
    }
}

pub(crate) fn q24_conj(q: &[Box24; 4]) -> [Box24; 4] {
    [q[0].clone(), q[1].neg(), q[2].neg(), q[3].neg()]
}

pub(crate) fn q24_mul(a: &[Box24; 4], b: &[Box24; 4]) -> [Box24; 4] {
    let [w, x, y, z] = a;
    let [ww, xx, yy, zz] = b;
    let c0 = w.mul(ww).sub(&x.mul(xx)).sub(&y.mul(yy)).sub(&z.mul(zz));
    let c1 = w.mul(xx).add(&x.mul(ww)).add(&y.mul(zz)).sub(&z.mul(yy));
    let c2 = w.mul(yy).sub(&x.mul(zz)).add(&y.mul(ww)).add(&z.mul(xx));
    let c3 = w.mul(zz).add(&x.mul(yy)).sub(&y.mul(xx)).add(&z.mul(ww));
    [c0, c1, c2, c3]
}

pub(crate) fn q24_sum(qs: &[[Box24; 4]]) -> [Box24; 4] {
    let mut out = [
        Box24::from_int(0),
        Box24::from_int(0),
        Box24::from_int(0),
        Box24::from_int(0),
    ];
    for q in qs {
        for i in 0..4 {
            out[i] = out[i].add(&q[i]);
        }
    }
    out
}

/// Exact permutation-sum determinant of an `n x n` `Box24` matrix (`n <= 6`),
/// matching `certify_pair_no_third.py::det`.
pub(crate) fn box24_det(rows: &[Vec<Box24>]) -> Box24 {
    let n = rows.len();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut total = Box24::from_int(0);
    fn next_perm(a: &mut [usize]) -> bool {
        let n = a.len();
        if n < 2 {
            return false;
        }
        let mut i = n - 2;
        while a[i] >= a[i + 1] {
            if i == 0 {
                return false;
            }
            i -= 1;
        }
        let mut j = n - 1;
        while a[j] <= a[i] {
            j -= 1;
        }
        a.swap(i, j);
        a[i + 1..].reverse();
        true
    }
    loop {
        let mut inv = 0usize;
        for i in 0..n {
            for j in (i + 1)..n {
                if perm[i] > perm[j] {
                    inv += 1;
                }
            }
        }
        let mut term = Box24::from_int(if inv % 2 == 0 { 1 } else { -1 });
        for (i, &j) in perm.iter().enumerate() {
            term = term.mul(&rows[i][j]);
        }
        total = total.add(&term);
        if !next_perm(&mut perm) {
            break;
        }
    }
    total
}

/// Build the `6x6` real imaginary-axis matrix `axrows(x)` for a `Box24` ray `x`.
pub(crate) fn axrows_box24(x: &[[Box24; 4]; 6]) -> Vec<Vec<Box24>> {
    let basis = [
        [
            Box24::from_int(1),
            Box24::from_int(0),
            Box24::from_int(0),
            Box24::from_int(0),
        ],
        [
            Box24::from_int(0),
            Box24::from_int(1),
            Box24::from_int(0),
            Box24::from_int(0),
        ],
        [
            Box24::from_int(0),
            Box24::from_int(0),
            Box24::from_int(1),
            Box24::from_int(0),
        ],
        [
            Box24::from_int(0),
            Box24::from_int(0),
            Box24::from_int(0),
            Box24::from_int(1),
        ],
    ];
    let mut rows = Vec::with_capacity(6);
    for &(r, s) in &[(1usize, 0usize), (2, 1), (0, 2)] {
        let mut row0 = Vec::with_capacity(6);
        let mut row1 = Vec::with_capacity(6);
        for k in 0..2 {
            for j in 1..4 {
                let prod = q24_mul(&q24_mul(&x[2 * r + k], &basis[j]), &q24_conj(&x[2 * s + k]));
                row0.push(prod[0].clone());
                row1.push(prod[1].clone());
            }
        }
        rows.push(row0);
        rows.push(row1);
    }
    rows
}

/// Resolve the repository's `One_equator_three_axes_verification` directory for tests.
#[cfg(test)]
pub(crate) fn verification_package_root() -> PathBuf {
    experiments_root().join("kits/one-equator-three-axes")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn neg_control_inner_numerator_center_overflow_fails_closed() {
        let huge = [i64::MAX; 20];
        let err = inner_numerator_center(&huge, &huge, 1).unwrap_err();
        assert!(
            err.contains("Overflow"),
            "expected Overflow error from inner_numerator_center, got: {err}"
        );
    }

    #[test]
    fn screen_upper_graph_large_scale_no_i64_overflow() {
        let centers = [[0i64; 20], [1i64; 20]];
        let radius = BigRational::new(BigInt::one(), pow10_bigint(9));
        let err = screen_upper_graph(&centers, i64::MAX, &radius, 100_000_000).unwrap_err();
        assert!(
            err.contains("not strictly disjoint"),
            "expected disjointness failure without 2*scale overflow, got: {err}"
        );
    }

    #[test]
    fn neg_control_screen_upper_graph_i128_min_witness_b_fails_closed() {
        // Challenger 2_1 Witness B (W2-C2): inner_numerator_center legitimately produces
        // [0, i128::MIN, 0, 0] with zero internal overflow; screen_upper_graph must reject
        // i128::MIN fail-closed via checked_abs() rather than wrapping in --release.
        let mut left = [0i64; 20];
        left[0] = CENTER_SCALE_I64;
        left[5] = i64::MIN;
        left[6] = i64::MIN;

        let mut right = [0i64; 20];
        right[0] = -CENTER_SCALE_I64;
        right[4] = i64::MIN;
        right[7] = i64::MIN;

        let comp = inner_numerator_center(&left, &right, CENTER_SCALE_I64)
            .expect("Witness B inner_numerator_center must produce exact [0, i128::MIN, 0, 0]");
        assert_eq!(comp, [0, i128::MIN, 0, 0]);

        let radius = BigRational::new(BigInt::one(), pow10_bigint(9));
        let err = screen_upper_graph(&[left, right], CENTER_SCALE_I64, &radius, 100_000_000)
            .unwrap_err();
        assert!(
            err.contains("Overflow"),
            "expected Overflow on Witness B in screen_upper_graph, got: {err}"
        );
    }

    #[test]
    fn neg_controls_screen_upper_graph_invalid_parameters_fail_closed() {
        let centers = [[0i64; 20], [CENTER_SCALE_I64; 20]];
        let radius = BigRational::new(BigInt::one(), pow10_bigint(9));
        let neg_radius = BigRational::new(BigInt::from(-1), BigInt::from(10));

        for bad_scale in [0i64, -1i64, i64::MIN] {
            let err = screen_upper_graph(&centers, bad_scale, &radius, 100_000_000).unwrap_err();
            assert!(
                err.contains("InvalidParameter"),
                "expected InvalidParameter for scale={bad_scale}, got: {err}"
            );
        }

        let err = screen_upper_graph(&centers, CENTER_SCALE_I64, &neg_radius, 100_000_000)
            .unwrap_err();
        assert!(
            err.contains("InvalidParameter"),
            "expected InvalidParameter for negative radius, got: {err}"
        );

        for bad_inv in [0i128, -1i128, i128::MIN] {
            let err = screen_upper_graph(&centers, CENTER_SCALE_I64, &radius, bad_inv).unwrap_err();
            assert!(
                err.contains("InvalidParameter"),
                "expected InvalidParameter for overlap_error_inv={bad_inv}, got: {err}"
            );
        }

        // Sweep check: krawczyk_contract_center also rejects non-positive scale / negative radius.
        let constraints = quartet_constraints_zsqrt3();
        let root_scale = pow10_bigint(50);
        let root_lo = (BigInt::from(3) * &root_scale * &root_scale).sqrt();
        let err = krawczyk_contract_center(
            &centers[0],
            0,
            &radius,
            &constraints,
            &root_scale,
            &root_lo,
        )
        .unwrap_err();
        assert!(
            err.contains("InvalidParameter"),
            "expected InvalidParameter for krawczyk scale=0, got: {err}"
        );
        let err = krawczyk_contract_center(
            &centers[0],
            CENTER_SCALE_I64,
            &neg_radius,
            &constraints,
            &root_scale,
            &root_lo,
        )
        .unwrap_err();
        assert!(
            err.contains("InvalidParameter"),
            "expected InvalidParameter for krawczyk negative radius, got: {err}"
        );
    }
}

#[cfg(test)]
fn experiments_root() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        if parent.join("kits").is_dir() || parent.join("evidence").is_dir() {
            return parent.to_path_buf();
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub");
        if candidate.join("kits").is_dir() || candidate.join("evidence").is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
