//! Shared fixed-triple bases, marked-root chart coordinates, exact Euclidean ball
//! arithmetic (`Q = 10^15`), zero-float inner-disk Rouché curvature (`atlas/curvature`),
//! marked-chart row curvature (`curvature_chart`), and spectral 4th-power curvature
//! (`curvature_tight`).
//!
//! Zero floating-point operations anywhere in this module.
//!
//! AuthorityEffect: None.

#![allow(dead_code)]

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};

use crate::archive_io::{ceil_sqrt_bigint, div_ceil_bigint, div_floor_bigint, isqrt_u128};
use crate::family_bounds::fixed_int::{dot_z, omega_roots, scale_bigint, ScaleR, ScaleZ, I256};

pub(crate) const BALL_Q: i128 = 1_000_000_000_000_000; // 10^15
pub(crate) const BALL_Q_U128: u128 = 1_000_000_000_000_000;

/// All 21 unordered pairs `(i, j)` with `0 <= i <= j < 6` matching
/// `itertools.combinations_with_replacement(range(6), 2)`.
pub(crate) const PAIRS_21: [(usize, usize); 21] = [
    (0, 0),
    (0, 1),
    (0, 2),
    (0, 3),
    (0, 4),
    (0, 5),
    (1, 1),
    (1, 2),
    (1, 3),
    (1, 4),
    (1, 5),
    (2, 2),
    (2, 3),
    (2, 4),
    (2, 5),
    (3, 3),
    (3, 4),
    (3, 5),
    (4, 4),
    (4, 5),
    (5, 5),
];

// ---------------------------------------------------------------------------
// Fixed alpha = 1 basis, exact Gaussian H matrix, and family_basis / point
// ---------------------------------------------------------------------------

/// Rows of `sqrt(6) * H` at `alpha = 1` as exact Gaussian integer pairs.
/// Matches `boundary_symmetry.py::exact_gaussian`.
pub(crate) fn exact_gaussian_h(i: usize, j: usize) -> (i64, i64) {
    const ROW_A: [(i64, i64); 3] = [(1, 0), (1, 0), (0, -1)];
    const ROW_C: [(i64, i64); 3] = [(1, 0), (1, 0), (-1, 0)];
    if i < 3 {
        let idx = (j % 3 + 3 - i % 3) % 3;
        if j < 3 {
            ROW_A[idx]
        } else {
            ROW_C[idx]
        }
    } else {
        let idx = (i % 3 + 3 - j % 3) % 3;
        let (r, b) = if j < 3 { ROW_C[idx] } else { ROW_A[idx] };
        if j < 3 {
            (r, -b)
        } else {
            (-r, b)
        }
    }
}

/// 18 unit columns of `[I_6, H, K]` at fixed `alpha = 1` in `ScaleZ`.
/// Matches `local_boundary.py::basis()`.
pub(crate) fn alpha1_basis() -> Result<[[ScaleZ; 6]; 18], String> {
    let row_a = [ScaleZ::ONE, ScaleZ::ONE, ScaleZ::from_int(0, -1)];
    let row_c = [ScaleZ::ONE, ScaleZ::ONE, ScaleZ::from_int(-1, 0)];
    let mut mat_a = [[ScaleZ::ZERO; 3]; 3];
    let mut mat_c = [[ScaleZ::ZERO; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let idx = (j + 3 - i) % 3;
            mat_a[i][j] = row_a[idx];
            mat_c[i][j] = row_c[idx];
        }
    }
    let rt6 = ScaleR::from_int(6).sqrt()?;
    let roots = omega_roots()?;
    let mut phase = [ScaleZ::ZERO; 3];
    for k in 0..3 {
        let mut sa = ScaleZ::ZERO;
        let mut sc = ScaleZ::ZERO;
        for j in 0..3 {
            let w = roots[(j * k) % 3];
            sa = sa + mat_a[0][j] * w;
            sc = sc + mat_c[0][j] * w;
        }
        let v = sa * sc;
        let denom = v.abs2().sqrt()?;
        phase[k] = (ScaleZ::IMAG * v.conj()).checked_div_real(denom)?;
    }

    let mut out = [[ScaleZ::ZERO; 6]; 18];
    for j in 0..6 {
        out[j][j] = ScaleZ::ONE;
    }
    for j in 0..6 {
        let v = j % 3;
        for i in 0..6 {
            let u = i % 3;
            let z = if i < 3 {
                if j < 3 {
                    mat_a[u][v]
                } else {
                    mat_c[u][v]
                }
            } else if j < 3 {
                mat_c[v][u].conj()
            } else {
                -mat_a[v][u].conj()
            };
            out[6 + j][i] = z.checked_div_real(rt6)?;

            let mut w = roots[(u * v) % 3];
            if i >= 3 {
                let p = if j < 3 { phase[v] } else { -phase[v] };
                w = w * p;
            }
            out[12 + j][i] = w.checked_div_real(rt6)?;
        }
    }
    Ok(out)
}

/// Apply the 3x3 block clock Fourier transform to a slice of 6-vectors.
/// Matches `verify_node.py::clock` and `verify_gram.py::coefficients`.
pub(crate) fn clock_transform(basis: &[[ScaleZ; 6]]) -> Result<Vec<[ScaleZ; 6]>, String> {
    let rt3 = ScaleR::from_int(3).sqrt()?;
    let roots = omega_roots()?;
    let mut out = Vec::with_capacity(basis.len());
    for native in basis {
        let mut row = [ScaleZ::ZERO; 6];
        for b in 0..2 {
            for mode in 0..3 {
                let mut acc = ScaleZ::ZERO;
                for j in 0..3 {
                    let idx = (3 - (mode * j) % 3) % 3;
                    acc = acc + roots[idx] * native[3 * b + j];
                }
                row[3 * b + mode] = acc.checked_div_real(rt3)?;
            }
        }
        out.push(row);
    }
    Ok(out)
}

/// Build the 18 unit columns `[I_6, H, K]` for parameterized cubic root triples `(pp, mm)`.
/// Matches `atlas/family_basis.py::build`.
pub(crate) fn family_basis_build(
    pp: &[ScaleZ; 3],
    mm: &[ScaleZ; 3],
) -> Result<[[ScaleZ; 6]; 18], String> {
    let a = [ScaleZ::ONE, pp[0].conj(), pp[2]];
    let c = [ScaleZ::ONE, mm[0].conj(), mm[2]];
    let rt6 = ScaleR::from_int(6).sqrt()?;
    let phase = omega_roots()?;

    let mut ak = [ScaleZ::ZERO; 3];
    let mut ck = [ScaleZ::ZERO; 3];
    for k in 0..3 {
        for j in 0..3 {
            let w = phase[(j * k) % 3];
            ak[k] = ak[k] + a[j] * w;
            ck[k] = ck[k] + c[j] * w;
        }
    }
    let mut kk = [ScaleZ::ZERO; 3];
    for k in 0..3 {
        let m = ak[k] * ck[k];
        let denom = m.abs2().sqrt()?;
        kk[k] = (ScaleZ::IMAG * m.conj()).checked_div_real(denom)?;
    }

    let mut out = [[ScaleZ::ZERO; 6]; 18];
    for j in 0..6 {
        out[j][j] = ScaleZ::ONE;
    }
    for j in 0..6 {
        let v = j % 3;
        for i in 0..6 {
            let u = i % 3;
            let val = if i < 3 {
                let idx = (v + 3 - u) % 3;
                if j < 3 {
                    a[idx]
                } else {
                    c[idx]
                }
            } else {
                let idx = (u + 3 - v) % 3;
                if j < 3 {
                    c[idx].conj()
                } else {
                    -a[idx].conj()
                }
            };
            out[6 + j][i] = val.checked_div_real(rt6)?;

            let sign_k = if i < 3 {
                ScaleZ::ONE
            } else if j < 3 {
                kk[v]
            } else {
                -kk[v]
            };
            out[12 + j][i] = (phase[(i * v) % 3] * sign_k).checked_div_real(rt6)?;
        }
    }
    Ok(out)
}

/// Verify MUB Gram enclosures on an 18-vector basis (`width < 10^-7`).
/// Matches `atlas/family_basis.py::ensure_gram`.
pub(crate) fn ensure_gram(basis: &[[ScaleZ; 6]; 18]) -> Result<(), String> {
    let max_width = I256::from_bigint(&(scale_bigint() / BigInt::from(10u32).pow(7)))?;
    let s_one = ScaleR::ONE.lo;
    let s_zero = I256::ZERO;
    for (m, a) in basis.iter().enumerate() {
        for (n, b) in basis.iter().enumerate() {
            let factor = if m / 6 == n / 6 {
                ScaleR::ONE
            } else {
                ScaleR::from_int(6)
            };
            let o = dot_z(a, b).abs2() * factor;
            let expected = if m == n || m / 6 != n / 6 {
                s_one
            } else {
                s_zero
            };
            if o.lo > expected || expected > o.hi {
                return Err(format!("ensure_gram enclosure miss at ({m}, {n})"));
            }
            if o.hi.sub_val(o.lo) >= max_width {
                return Err(format!("ensure_gram interval too wide at ({m}, {n})"));
            }
        }
    }
    Ok(())
}

/// Exact Rouché root enclosure at coarse radius `10^-12`.
/// Matches `atlas/family_basis.py::roots`.
pub(crate) fn family_basis_roots(
    alpha: ScaleZ,
    proposals: &[(BigRational, BigRational); 3],
) -> Result<[ScaleZ; 3], String> {
    let rho = ScaleR::from_ratio_i128(1, 1_000_000_000_000)?;
    let mut result = [ScaleZ::ZERO; 3];
    for (idx, (re_q, im_q)) in proposals.iter().enumerate() {
        let z = ScaleZ::new(ScaleR::from_rational(re_q)?, ScaleR::from_rational(im_q)?);
        let p = ((z - alpha) * z + alpha.conj()) * z - ScaleZ::ONE;
        let dp = (ScaleZ::from_int(3, 0) * z - ScaleZ::from_int(2, 0) * alpha) * z + alpha.conj();
        let low = dp.abs2().sqrt()? * rho;
        let p_up = I256::from_u256(p.l1_upper_u256());
        let q_up = I256::from_u256((ScaleZ::from_int(3, 0) * z - alpha).l1_upper_u256());
        let high = ScaleR::from_raw(p_up, p_up)
            + ScaleR::from_raw(q_up, q_up) * rho * rho
            + rho * rho * rho;
        if high.hi >= low.lo {
            return Err(format!("family_basis Rouché test failed on root {idx}"));
        }
        let err = ScaleR::from_raw(rho.hi.neg_val(), rho.hi);
        result[idx] = ScaleZ::new(z.r + err, z.i + err);
    }
    for i in 0..3 {
        for j in (i + 1)..3 {
            if !(result[i] - result[j]).abs2().lo.is_positive() {
                return Err(format!("family_basis roots {i} and {j} not separated"));
            }
        }
    }
    Ok(result)
}

/// Möbius unit-circle rational map `mob(t) = ((1-t^2) + 2 i t) / (1+t^2)`.
/// Matches `chart/point.py::mob`.
pub(crate) fn mobius_scale(t: &BigRational) -> Result<ScaleZ, String> {
    let t2 = t * t;
    let b = BigRational::one() + &t2;
    let re = (BigRational::one() - &t2) / &b;
    let im = (BigRational::from_integer(BigInt::from(2)) * t) / &b;
    Ok(ScaleZ::new(
        ScaleR::from_rational(&re)?,
        ScaleR::from_rational(&im)?,
    ))
}

/// Marked-root coordinates `(pp, mm, alpha)` at rational `(u, v)`.
/// Matches `chart/point.py::coordinates`.
pub(crate) fn point_coordinates(
    u: &BigRational,
    v: &BigRational,
) -> Result<([ScaleZ; 3], [ScaleZ; 3], ScaleZ), String> {
    let z = mobius_scale(u)?;
    let w = ScaleZ::IMAG * mobius_scale(v)?;
    let a = (z * z).conj();
    let c = (w * w).conj();
    let det = (z.conj() * w).i;
    if !det.lo.is_positive() {
        return Err("point_coordinates: det <= 0".to_string());
    }
    let rhs = (-(a + c)).checked_div_real(ScaleR::from_int(2))?;
    let x_coord = (rhs.conj() * w).i.checked_div(det)?;
    let y_coord = (z.conj() * rhs).i.checked_div(det)?;

    let g_x = (ScaleR::ONE - x_coord * x_coord).sqrt()?;
    let g_y = (ScaleR::ONE - y_coord * y_coord).sqrt()?;
    let pp = [
        a,
        z * ScaleZ::new(x_coord, g_x),
        z * ScaleZ::new(x_coord, -g_x),
    ];
    let mm = [
        c,
        w * ScaleZ::new(y_coord, g_y),
        w * ScaleZ::new(y_coord, -g_y),
    ];
    let alpha = a + z * ScaleZ::from_re(ScaleR::from_int(2) * x_coord);
    Ok((pp, mm, alpha))
}

/// Clock-basis 18 vectors and `alpha` at rational marked coordinates `(u, v)`.
/// Matches `chart/point.py::exact_clock`.
pub(crate) fn exact_clock(
    u: &BigRational,
    v: &BigRational,
) -> Result<([[ScaleZ; 6]; 18], ScaleZ), String> {
    let (pp, mm, alpha) = point_coordinates(u, v)?;
    let built = family_basis_build(&pp, &mm)?;
    let clk = clock_transform(&built)?;
    let arr: [[ScaleZ; 6]; 18] = clk
        .try_into()
        .map_err(|_| "exact_clock length mismatch".to_string())?;
    Ok((arr, alpha))
}

/// Exact algebraic double-collision tip `alpha = exp(i pi/6) * sqrt(-9 + 6 sqrt(3))`
/// and its 18 clock-basis rays. Matches `strongest/tip.py::tip_clock`.
pub(crate) fn tip_clock() -> Result<([[ScaleZ; 6]; 18], ScaleZ), String> {
    let rt3 = ScaleR::from_int(3).sqrt()?;
    let r = (ScaleR::from_int(-9) + ScaleR::from_int(6) * rt3).sqrt()?;
    let two = ScaleR::from_int(2);
    let alpha = ScaleZ::new((r * rt3).checked_div(two)?, r.checked_div(two)?);
    let repeated = |t: ScaleZ| -> Result<ScaleZ, String> {
        let den = ScaleZ::from_int(2, 0) * (ScaleZ::from_int(3, 0) * t.conj() - t * t);
        let num = ScaleZ::from_re(ScaleR::from_int(9) - t.abs2()) * den.conj();
        num.checked_div_real(den.abs2())
    };
    let a = repeated(alpha)?;
    let b = repeated(-alpha)?;
    let pp = [a, a, (a * a).conj()];
    let mm = [b, b, (b * b).conj()];
    for (order, param) in [(pp, alpha), (mm, -alpha)] {
        for rr in order {
            let err = ((rr - param) * rr + param.conj()) * rr - ScaleZ::ONE;
            if !err.r.contains_zero() || !err.i.contains_zero() {
                return Err("tip_clock repeated root cubic residual does not contain 0".to_string());
            }
        }
    }
    let built = family_basis_build(&pp, &mm)?;
    let clk = clock_transform(&built)?;
    let arr: [[ScaleZ; 6]; 18] = clk
        .try_into()
        .map_err(|_| "tip_clock length mismatch".to_string())?;
    Ok((arr, alpha))
}

/// Marked coordinates `(u_c, v_c)` of the algebraic double-collision tip.
/// Matches `strongest/moving_tip.py::rational_uv`.
pub(crate) fn tip_rational_uv() -> Result<(ScaleR, ScaleR), String> {
    let (_, alpha) = tip_clock()?;
    let repeated = |t: ScaleZ| -> Result<ScaleZ, String> {
        let den = ScaleZ::from_int(2, 0) * (ScaleZ::from_int(3, 0) * t.conj() - t * t);
        let num = ScaleZ::from_re(ScaleR::from_int(9) - t.abs2()) * den.conj();
        num.checked_div_real(den.abs2())
    };
    let a = repeated(alpha)?;
    let c = repeated(-alpha)?;
    let two = ScaleR::from_int(2);
    let z = ((ScaleR::ONE + a.r).checked_div(two)?).sqrt()?;
    let w = ((ScaleR::ONE - c.r).checked_div(two)?).sqrt()?;
    let uc = (-a.i).checked_div(two * z * (ScaleR::ONE + z))?;
    let vc = c.i.checked_div(two * w * (ScaleR::ONE + w))?;
    Ok((uc, vc))
}

// ---------------------------------------------------------------------------
// Exact Complex Euclidean Ball `Ball` (`Q = 10^15`) & 1D Jet `Jet1`
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ChartArithErr {
    Arith(String),
}

impl From<ChartArithErr> for String {
    fn from(err: ChartArithErr) -> Self {
        match err {
            ChartArithErr::Arith(msg) => msg,
        }
    }
}

#[inline]
pub(crate) fn div_floor_i128(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0);
    let q = a / b;
    let r = a % b;
    if r < 0 {
        q - 1
    } else {
        q
    }
}

#[inline]
pub(crate) fn up_i128(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0);
    let q = a / b;
    let r = a % b;
    if r > 0 {
        q + 1
    } else {
        q
    }
}

#[inline]
fn isqrt_sum_sq_i128(x: i128, y: i128) -> Result<i128, ChartArithErr> {
    let ax = x.unsigned_abs();
    let ay = y.unsigned_abs();
    if ax < (1u128 << 63) && ay < (1u128 << 63) {
        let sum = ax * ax + ay * ay;
        return Ok(isqrt_u128(sum) as i128);
    }
    let bx = BigInt::from(ax);
    let by = BigInt::from(ay);
    let sum = &bx * &bx + &by * &by;
    sum.sqrt()
        .to_i128()
        .ok_or_else(|| ChartArithErr::Arith("ball magnitude overflowed i128".to_string()))
}

#[inline]
fn mul_div_floor_q(
    a: i128,
    b: i128,
    c: i128,
    d: i128,
    sub_second: bool,
) -> Result<i128, ChartArithErr> {
    // Compute floor((a * b +/- c * d) / Q) without i128 overflow.
    if let (Some(p1), Some(p2)) = (a.checked_mul(b), c.checked_mul(d)) {
        let combined = if sub_second {
            p1.checked_sub(p2)
        } else {
            p1.checked_add(p2)
        };
        if let Some(num) = combined {
            return Ok(div_floor_i128(num, BALL_Q));
        }
    }
    let p1 = BigInt::from(a) * BigInt::from(b);
    let p2 = BigInt::from(c) * BigInt::from(d);
    let num = if sub_second { p1 - p2 } else { p1 + p2 };
    div_floor_bigint(&num, &BigInt::from(BALL_Q))
        .to_i128()
        .ok_or_else(|| ChartArithErr::Arith("Ball::mul real/imag overflowed i128".to_string()))
}

#[inline]
fn mul_rad_q(am: i128, br: i128, bm: i128, ar: i128) -> Result<i128, ChartArithErr> {
    if let (Some(t1), Some(t2), Some(t3)) =
        (am.checked_mul(br), bm.checked_mul(ar), ar.checked_mul(br))
    {
        if let Some(s) = t1.checked_add(t2).and_then(|v| v.checked_add(t3)) {
            return Ok(up_i128(s, BALL_Q) + 2);
        }
    }
    let num = BigInt::from(am) * BigInt::from(br)
        + BigInt::from(bm) * BigInt::from(ar)
        + BigInt::from(ar) * BigInt::from(br);
    let q = div_ceil_bigint(&num, &BigInt::from(BALL_Q)) + BigInt::from(2u32);
    q.to_i128()
        .ok_or_else(|| ChartArithErr::Arith("Ball::mul radius overflowed i128".to_string()))
}

/// Complex Euclidean ball `(x/Q + i y/Q) + B(0, r/Q)` with cached upper norm `m = isqrt(x^2+y^2)+1`.
/// Matches `atlas/curvature.py::B` exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Ball {
    pub x: i128,
    pub y: i128,
    pub r: i128,
    pub m: i128,
}

impl Ball {
    pub(crate) const ZERO: Self = Self {
        x: 0,
        y: 0,
        r: 0,
        m: 1,
    };
    pub(crate) const ONE: Self = Self {
        x: BALL_Q,
        y: 0,
        r: 0,
        m: BALL_Q + 1,
    };
    pub(crate) const IMAG: Self = Self {
        x: 0,
        y: BALL_Q,
        r: 0,
        m: BALL_Q + 1,
    };

    pub(crate) fn new(x: i128, y: i128, r: i128) -> Result<Self, ChartArithErr> {
        let m = isqrt_sum_sq_i128(x, y)? + 1;
        Ok(Self { x, y, r, m })
    }

    pub(crate) fn from_real(x: i128) -> Self {
        Self {
            x,
            y: 0,
            r: 0,
            m: x.abs() + 1,
        }
    }

    pub(crate) fn omega() -> Self {
        // om = B(-Q//2, isqrt(3*Q*Q)//2, 1)
        let sq3q = isqrt_u128(3 * BALL_Q_U128 * BALL_Q_U128) as i128;
        Self::new(-BALL_Q / 2, sq3q / 2, 1).expect("omega ball")
    }

    pub(crate) fn w3() -> [Self; 3] {
        let om = Self::omega();
        [Self::ONE, om, om.conj()]
    }

    pub(crate) fn rt2() -> Self {
        let sq2q = isqrt_u128(2 * BALL_Q_U128 * BALL_Q_U128) as i128;
        Self::new(sq2q, 0, 1).expect("rt2 ball")
    }

    pub(crate) fn rat(q: &BigRational) -> Result<Self, ChartArithErr> {
        let scaled = q * BigRational::from_integer(BigInt::from(BALL_Q));
        if scaled.denom().is_one() {
            let x = scaled
                .numer()
                .to_i128()
                .ok_or_else(|| ChartArithErr::Arith("Ball::rat integer overflow".to_string()))?;
            Ok(Self::from_real(x))
        } else {
            let x = div_floor_bigint(scaled.numer(), scaled.denom())
                .to_i128()
                .ok_or_else(|| ChartArithErr::Arith("Ball::rat floor overflow".to_string()))?;
            Self::new(x, 0, 1)
        }
    }

    pub(crate) fn add(self, rhs: Self) -> Result<Self, ChartArithErr> {
        let x = self
            .x
            .checked_add(rhs.x)
            .ok_or_else(|| ChartArithErr::Arith("Ball::add x overflow".to_string()))?;
        let y = self
            .y
            .checked_add(rhs.y)
            .ok_or_else(|| ChartArithErr::Arith("Ball::add y overflow".to_string()))?;
        let r = self
            .r
            .checked_add(rhs.r)
            .ok_or_else(|| ChartArithErr::Arith("Ball::add r overflow".to_string()))?;
        Self::new(x, y, r)
    }

    #[inline]
    pub(crate) fn neg(self) -> Self {
        Self {
            x: -self.x,
            y: -self.y,
            r: self.r,
            m: self.m,
        }
    }

    pub(crate) fn sub(self, rhs: Self) -> Result<Self, ChartArithErr> {
        self.add(rhs.neg())
    }

    #[inline]
    pub(crate) fn conj(self) -> Self {
        Self {
            x: self.x,
            y: -self.y,
            r: self.r,
            m: self.m,
        }
    }

    pub(crate) fn mul(self, rhs: Self) -> Result<Self, ChartArithErr> {
        let rad = mul_rad_q(self.m, rhs.r, rhs.m, self.r)?;
        let x = mul_div_floor_q(self.x, rhs.x, self.y, rhs.y, true)?;
        let y = mul_div_floor_q(self.x, rhs.y, self.y, rhs.x, false)?;
        Self::new(x, y, rad)
    }

    pub(crate) fn inv(self) -> Result<Self, ChartArithErr> {
        let low = self.m - 1;
        if low <= self.r {
            return Err(ChartArithErr::Arith("denominator touches zero".to_string()));
        }
        let bx = BigInt::from(self.x);
        let by = BigInt::from(self.y);
        let den = &bx * &bx + &by * &by;
        let q2 = BigInt::from(BALL_Q) * BigInt::from(BALL_Q);
        let low_b = BigInt::from(low);
        let r_b = BigInt::from(self.r);
        let rad_den = &low_b * (&low_b - &r_b);
        let rad = (div_ceil_bigint(&(&q2 * &r_b), &rad_den) + BigInt::from(2u32))
            .to_i128()
            .ok_or_else(|| ChartArithErr::Arith("Ball::inv rad overflow".to_string()))?;
        let x = div_floor_bigint(&(&q2 * &bx), &den)
            .to_i128()
            .ok_or_else(|| ChartArithErr::Arith("Ball::inv x overflow".to_string()))?;
        let y = div_floor_bigint(&(-(&q2 * &by)), &den)
            .to_i128()
            .ok_or_else(|| ChartArithErr::Arith("Ball::inv y overflow".to_string()))?;
        Self::new(x, y, rad)
    }

    pub(crate) fn div(self, rhs: Self) -> Result<Self, ChartArithErr> {
        self.mul(rhs.inv()?)
    }

    pub(crate) fn scale(self, n: i128) -> Result<Self, ChartArithErr> {
        let x = self
            .x
            .checked_mul(n)
            .ok_or_else(|| ChartArithErr::Arith("Ball::scale x overflow".to_string()))?;
        let y = self
            .y
            .checked_mul(n)
            .ok_or_else(|| ChartArithErr::Arith("Ball::scale y overflow".to_string()))?;
        let r = self
            .r
            .checked_mul(n.abs())
            .ok_or_else(|| ChartArithErr::Arith("Ball::scale r overflow".to_string()))?;
        Self::new(x, y, r)
    }

    pub(crate) fn over(self, n: i128) -> Result<Self, ChartArithErr> {
        debug_assert!(n > 0);
        Self::new(
            div_floor_i128(self.x, n),
            div_floor_i128(self.y, n),
            up_i128(self.r, n) + 2,
        )
    }

    pub(crate) fn inflate(self, extra: i128) -> Result<Self, ChartArithErr> {
        let r = self
            .r
            .checked_add(extra)
            .ok_or_else(|| ChartArithErr::Arith("Ball::inflate overflow".to_string()))?;
        Ok(Self {
            x: self.x,
            y: self.y,
            r,
            m: self.m,
        })
    }

    #[inline]
    pub(crate) fn upper(self) -> i128 {
        self.m + self.r
    }

    #[inline]
    pub(crate) fn lower(self) -> i128 {
        (self.m - 1 - self.r).max(0)
    }
}

/// 1D second-order jet `(a, d, dd)` over `Ball`. Matches `atlas/curvature.py::J`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Jet1 {
    pub a: Ball,
    pub d: Ball,
    pub dd: Ball,
}

impl Jet1 {
    pub(crate) const ZERO: Self = Self {
        a: Ball::ZERO,
        d: Ball::ZERO,
        dd: Ball::ZERO,
    };

    pub(crate) fn constant(a: Ball) -> Self {
        Self {
            a,
            d: Ball::ZERO,
            dd: Ball::ZERO,
        }
    }

    pub(crate) fn add(self, rhs: Self) -> Result<Self, ChartArithErr> {
        Ok(Self {
            a: self.a.add(rhs.a)?,
            d: self.d.add(rhs.d)?,
            dd: self.dd.add(rhs.dd)?,
        })
    }

    pub(crate) fn neg(self) -> Self {
        Self {
            a: self.a.neg(),
            d: self.d.neg(),
            dd: self.dd.neg(),
        }
    }

    pub(crate) fn conj(self) -> Self {
        Self {
            a: self.a.conj(),
            d: self.d.conj(),
            dd: self.dd.conj(),
        }
    }

    pub(crate) fn mul(self, rhs: Self) -> Result<Self, ChartArithErr> {
        let a = self.a.mul(rhs.a)?;
        let d = self.d.mul(rhs.a)?.add(self.a.mul(rhs.d)?)?;
        let dd = self
            .dd
            .mul(rhs.a)?
            .add(self.d.mul(rhs.d)?.scale(2)?)?
            .add(self.a.mul(rhs.dd)?)?;
        Ok(Self { a, d, dd })
    }

    pub(crate) fn inv(self) -> Result<Self, ChartArithErr> {
        let a = self.a.inv()?;
        let d = self.d.mul(a)?.mul(a)?.neg();
        let dd = self
            .d
            .mul(d)?
            .scale(2)?
            .add(self.dd.mul(a)?)?
            .neg()
            .mul(a)?;
        Ok(Self { a, d, dd })
    }

    pub(crate) fn times(self, n: i128) -> Result<Self, ChartArithErr> {
        Ok(Self {
            a: self.a.scale(n)?,
            d: self.d.scale(n)?,
            dd: self.dd.scale(n)?,
        })
    }

    pub(crate) fn half(self) -> Result<Self, ChartArithErr> {
        Ok(Self {
            a: self.a.over(2)?,
            d: self.d.over(2)?,
            dd: self.dd.over(2)?,
        })
    }

    pub(crate) fn imag(self) -> Result<Self, ChartArithErr> {
        Ok(Self {
            a: Ball::new(self.a.y, 0, self.a.r)?,
            d: Ball::new(self.d.y, 0, self.d.r)?,
            dd: Ball::new(self.dd.y, 0, self.dd.r)?,
        })
    }
}

// ---------------------------------------------------------------------------
// Zero-Float Inner-Disk Curvature (`atlas/curvature.py`)
// ---------------------------------------------------------------------------

/// Pure integer fixed-point complex homotopy Newton proposal at scale `P = 10^16`
/// rounded to `Q = 10^15`. Completely eliminates `cmath` / floating point; every
/// proposed root is rigorously certified by `enclosed_alpha_roots` via exact Rouché.
fn center_root_exact(a: Ball, sign: i128) -> Result<[Ball; 3], ChartArithErr> {
    const P: i128 = 10_000_000_000_000_000; // 10^16
    const P_U128: u128 = 10_000_000_000_000_000;
    const SCALE_UP: i128 = 10; // P / Q

    let vx_full = a.x * sign * SCALE_UP;
    let vy_full = a.y * sign * SCALE_UP;

    let half_p = P / 2;
    let sq3_half_p = (isqrt_u128(3 * P_U128 * P_U128) / 2) as i128;
    let starts: [(i128, i128); 3] = [(-half_p, -sq3_half_p), (P, 0), (-half_p, sq3_half_p)];

    let cmul = |u: (i128, i128), v: (i128, i128)| -> (i128, i128) {
        let re = (BigInt::from(u.0) * BigInt::from(v.0) - BigInt::from(u.1) * BigInt::from(v.1))
            / BigInt::from(P);
        let im = (BigInt::from(u.0) * BigInt::from(v.1) + BigInt::from(u.1) * BigInt::from(v.0))
            / BigInt::from(P);
        (re.to_i128().unwrap_or(0), im.to_i128().unwrap_or(0))
    };

    let mut ans = [Ball::ZERO; 3];
    for (idx, start) in starts.iter().enumerate() {
        let mut z = *start;
        for step in 1..=8i128 {
            let v = (vx_full * step / 8, vy_full * step / 8);
            let vc = (v.0, -v.1);
            for _ in 0..10 {
                // der = (3*z - 2*v)*z + conj(v)
                let t1 = (3 * z.0 - 2 * v.0, 3 * z.1 - 2 * v.1);
                let prod_d = cmul(t1, z);
                let der = (prod_d.0 + vc.0, prod_d.1 + vc.1);
                let d_re = BigInt::from(der.0);
                let d_im = BigInt::from(der.1);
                let d_norm2 = &d_re * &d_re + &d_im * &d_im;
                // Require |der| >= 10^-12 * P = 10^4 -> |der|^2 >= 10^8.
                if d_norm2 < BigInt::from(100_000_000u64) {
                    return Err(ChartArithErr::Arith("proposal collision".to_string()));
                }
                // poly = ((z - v)*z + conj(v))*z - 1
                let zmv = (z.0 - v.0, z.1 - v.1);
                let p1 = cmul(zmv, z);
                let p2 = (p1.0 + vc.0, p1.1 + vc.1);
                let p3 = cmul(p2, z);
                let poly = (p3.0 - P, p3.1);

                // delta = (poly * conj(der) * P) / |der|^2
                let p_re = BigInt::from(poly.0);
                let p_im = BigInt::from(poly.1);
                let num_re = (&p_re * &d_re + &p_im * &d_im) * BigInt::from(P);
                let num_im = (&p_im * &d_re - &p_re * &d_im) * BigInt::from(P);
                let step_re = (num_re / &d_norm2)
                    .to_i128()
                    .ok_or_else(|| ChartArithErr::Arith("Newton step overflow".to_string()))?;
                let step_im = (num_im / &d_norm2)
                    .to_i128()
                    .ok_or_else(|| ChartArithErr::Arith("Newton step overflow".to_string()))?;
                z = (z.0 - step_re, z.1 - step_im);
            }
        }
        // Round to nearest Q = P / 10.
        let rx = if z.0 >= 0 {
            (z.0 + 5) / 10
        } else {
            (z.0 - 5) / 10
        };
        let ry = if z.1 >= 0 {
            (z.1 + 5) / 10
        } else {
            (z.1 - 5) / 10
        };
        ans[idx] = Ball::new(rx, ry, 0)?;
    }
    Ok(ans)
}

/// Rigorous Rouché cubic-root enclosure on an alpha ball.
/// Matches `atlas/curvature.py::enclosed`.
fn enclosed_alpha_roots(a: Ball, sign: i128) -> Result<(Ball, [Ball; 3]), ChartArithErr> {
    let ac = Ball::new(a.x * sign, a.y * sign, 0)?;
    let v = a.scale(sign)?;
    let centers = center_root_exact(a, sign)?;
    let w3 = Ball::w3();
    let targets = [w3[2], Ball::ONE, w3[1]];
    let q_big = BigInt::from(BALL_Q);
    let q2_big = &q_big * &q_big;
    let ar_big = BigInt::from(a.r);

    let mut roots = [Ball::ZERO; 3];
    for (i, c) in centers.iter().enumerate() {
        let err = c
            .sub(ac)?
            .mul(*c)?
            .add(ac.conj())?
            .mul(*c)?
            .sub(Ball::ONE)?
            .upper();
        let ds = c
            .scale(3)?
            .sub(ac.scale(2)?)?
            .mul(*c)?
            .add(ac.conj())?
            .lower();
        let quad = c.scale(3)?.sub(ac)?.upper();

        let err_b = BigInt::from(err);
        let ds_b = BigInt::from(ds);
        let quad_b = BigInt::from(quad);
        let cm_b = BigInt::from(c.m);

        let mut rho = BigInt::from(20u32);
        let mut converged = false;
        for _ in 0..50 {
            let n = &cm_b + &rho;
            let t1 = div_ceil_bigint(&(&ar_big * (&n * &n + &n * &q_big)), &q2_big);
            let t2 = div_ceil_bigint(&(&quad_b * &rho * &rho), &q2_big);
            let t3 = div_ceil_bigint(&(&rho * &rho * &rho), &q2_big);
            let rhs = &err_b + t1 + t2 + t3;
            if &ds_b * &rho > &rhs * &q_big {
                converged = true;
                break;
            }
            if ds_b.is_zero() {
                return Err(ChartArithErr::Arith("multiple center root".to_string()));
            }
            let next_rho = div_ceil_bigint(
                &(&rhs * &q_big * BigInt::from(21u32)),
                &(&ds_b * BigInt::from(20u32)),
            );
            rho = (&rho + BigInt::from(5u32)).max(next_rho);
            if rho > BigInt::from(BALL_Q / 2) {
                return Err(ChartArithErr::Arith("root enclosure too wide".to_string()));
            }
        }
        if !converged {
            return Err(ChartArithErr::Arith("Rouche inconclusive".to_string()));
        }
        let rho_i128 = rho
            .to_i128()
            .ok_or_else(|| ChartArithErr::Arith("rho overflow".to_string()))?;
        let z = Ball::new(c.x, c.y, rho_i128)?;
        let dots = [
            z.mul(targets[0].conj())?,
            z.mul(targets[1].conj())?,
            z.mul(targets[2].conj())?,
        ];
        for j in 0..3 {
            if j != i && dots[i].x - dots[i].r <= dots[j].x + dots[j].r {
                return Err(ChartArithErr::Arith("root labels unresolved".to_string()));
            }
        }
        roots[i] = z;
    }
    Ok((v, roots))
}

fn jet_roots(v: Ball, zs: &[Ball; 3], axis_d: Ball) -> Result<[Jet1; 3], ChartArithErr> {
    let mut ans = [Jet1::ZERO; 3];
    for (idx, &z) in zs.iter().enumerate() {
        let der = z.scale(3)?.sub(v.scale(2)?)?.mul(z)?.add(v.conj())?;
        let dz = axis_d
            .mul(z)?
            .mul(z)?
            .sub(axis_d.conj().mul(z)?)?
            .div(der)?;
        let term1 = axis_d
            .scale(4)?
            .mul(z)?
            .sub(axis_d.conj().scale(2)?)?
            .mul(dz)?;
        let term2 = z.scale(6)?.sub(v.scale(2)?)?.mul(dz)?.mul(dz)?;
        let ddz = term1.sub(term2)?.div(der)?;
        ans[idx] = Jet1 {
            a: z,
            d: dz,
            dd: ddz,
        };
    }
    Ok(ans)
}

fn alpha_normbound(zd: &[(Ball, [Ball; 3]); 2], axis: Ball) -> Result<i128, ChartArithErr> {
    let w3 = Ball::w3();
    let mut aw = [[Jet1::ZERO; 3]; 2];
    for (idx, ((v, zs), sg)) in zd.iter().zip([1i128, -1i128]).enumerate() {
        let zz = jet_roots(*v, zs, axis.scale(sg)?)?;
        let row = [Jet1::constant(Ball::ONE), zz[0].conj(), zz[2]];
        for k in 0..3 {
            let mut acc = Jet1::ZERO;
            for j in 0..3 {
                acc = acc.add(row[j].mul(Jet1::constant(w3[(j * k) % 3]))?)?;
            }
            aw[idx][k] = acc;
        }
    }
    let aa = aw[0];
    let cc = aw[1];
    let first = [
        aa[0],
        aa[1],
        aa[2],
        cc[0].conj(),
        cc[1].conj(),
        cc[2].conj(),
    ];
    let second = [
        cc[0],
        cc[1],
        cc[2],
        aa[0].conj().neg(),
        aa[1].conj().neg(),
        aa[2].conj().neg(),
    ];
    let mut products = [[Jet1::ZERO; 21]; 2];
    for (s_idx, seed) in [first, second].iter().enumerate() {
        for (p_idx, &(i, j)) in PAIRS_21.iter().enumerate() {
            products[s_idx][p_idx] = seed[i].mul(seed[j])?;
        }
    }
    let mut phi = [Jet1::ZERO; 3];
    for k in 0..3 {
        let z = aa[k].mul(cc[k])?;
        phi[k] = z.conj().mul(z.inv()?)?.neg();
    }
    let rt2 = Ball::rt2();
    let mut rows = [0i128; 21];
    for (a1, &(i, j)) in PAIRS_21.iter().enumerate() {
        for a2 in a1..21 {
            let (k, l) = PAIRS_21[a2];
            if (i + j) % 3 != (k + l) % 3 {
                continue;
            }
            let mut d2 = Ball::ZERO;
            for s in &products {
                let f = s[a1];
                let g = s[a2];
                let term =
                    f.dd.mul(g.a.conj())?
                        .add(f.d.mul(g.d.conj())?.scale(2)?)?
                        .add(f.a.mul(g.dd.conj())?)?;
                d2 = d2.add(term)?;
            }
            d2 = d2.over(324)?;
            if i != j {
                d2 = d2.mul(rt2)?;
            }
            if k != l {
                d2 = d2.mul(rt2)?;
            }
            if i == j && k == l && k == i + 3 {
                d2 = d2.add(phi[i].dd.conj().over(6)?)?;
            }
            let u = d2.upper();
            rows[a1] += u;
            if a2 != a1 {
                rows[a2] += u;
            }
        }
    }
    Ok(rows.into_iter().max().unwrap_or(0))
}

/// Certified second-derivative upper bounds `(M_xx, M_yy)` on an alpha rectangle `[x0, x0+side] x [y0, y0+side]`.
/// Matches `atlas/curvature.py::curvature`.
pub(crate) fn alpha_curvature(
    x0: &BigRational,
    y0: &BigRational,
    side: &BigRational,
) -> Result<(i128, i128), ChartArithErr> {
    let half = side / BigRational::from_integer(BigInt::from(2));
    let midx = Ball::rat(&(x0 + &half))?;
    let midy = Ball::rat(&(y0 + &half))?;
    let side_b = Ball::rat(side)?;
    let delta = up_i128(side_b.upper() * 708, 1000) + 3;
    let a = Ball::new(midx.x, midy.x, delta)?;
    if a.upper() >= BALL_Q {
        return Err(ChartArithErr::Arith("outside inner alpha disk".to_string()));
    }
    let zd = [enclosed_alpha_roots(a, 1)?, enclosed_alpha_roots(a, -1)?];
    let m_xx = alpha_normbound(&zd, Ball::ONE)?;
    let m_yy = alpha_normbound(&zd, Ball::IMAG)?;
    Ok((m_xx, m_yy))
}

// ---------------------------------------------------------------------------
// Marked-Chart Curvature (`curvature_chart.py` and `curvature_tight.py`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub(crate) struct PreparedChart {
    pub z: Jet1,
    pub w: Jet1,
    pub a: Jet1,
    pub c: Jet1,
    pub det: Jet1,
    pub x: Jet1,
    pub y: Jet1,
    pub alpha: Jet1,
}

fn mobius_jet(
    t: &BigRational,
    side: &BigRational,
    active: bool,
    rotate: bool,
) -> Result<Jet1, ChartArithErr> {
    let half = side / BigRational::from_integer(BigInt::from(2));
    let m = t + &half;
    let mr = Ball::rat(&m)?;
    let i_m = Ball::IMAG.mul(mr)?;
    let denominator = Ball::ONE.sub(i_m)?;
    let inv = denominator.inv()?;
    let mut value = Ball::ONE.add(i_m)?.mul(inv)?;
    let mut derivative = Ball::IMAG.scale(2)?.mul(inv)?.mul(inv)?;
    let mut second = inv.mul(inv)?.mul(inv)?.scale(-4)?;

    let hw_num = side.numer() * BigInt::from(BALL_Q);
    let hw_den = side.denom() * BigInt::from(2u32);
    let halfwidth = div_ceil_bigint(&hw_num, &hw_den)
        .to_i128()
        .ok_or_else(|| ChartArithErr::Arith("mobius halfwidth overflow".to_string()))?;

    value = value.inflate(2 * halfwidth)?;
    derivative = if active {
        derivative.inflate(4 * halfwidth)?
    } else {
        Ball::ZERO
    };
    second = if active {
        second.inflate(12 * halfwidth)?
    } else {
        Ball::ZERO
    };
    if rotate {
        value = Ball::IMAG.mul(value)?;
        derivative = Ball::IMAG.mul(derivative)?;
        second = Ball::IMAG.mul(second)?;
    }
    Ok(Jet1 {
        a: value,
        d: derivative,
        dd: second,
    })
}

/// Matches `chart/curvature_chart.py::prepared`.
pub(crate) fn prepared_chart(
    u: &BigRational,
    v: &BigRational,
    side: &BigRational,
    axis: usize,
) -> Result<PreparedChart, ChartArithErr> {
    let z = mobius_jet(u, side, axis == 0, false)?;
    let w = mobius_jet(v, side, axis == 1, true)?;
    let a = z.conj().mul(z.conj())?;
    let c = w.conj().mul(w.conj())?;
    let det = z.conj().mul(w)?.imag()?;
    if det.a.lower() == 0 {
        return Err(ChartArithErr::Arith(
            "marked determinant unresolved: subdivide square".to_string(),
        ));
    }
    let inv = det.inv()?;
    let zz_ww = z.mul(z)?.add(w.mul(w)?)?;
    let x = zz_ww.mul(w)?.imag()?.half()?.mul(inv)?.neg();
    let y = zz_ww.mul(z)?.imag()?.half()?.mul(inv)?;
    let alpha = a.add(x.mul(z)?.times(2)?)?;
    Ok(PreparedChart {
        z,
        w,
        a,
        c,
        det,
        x,
        y,
        alpha,
    })
}

fn real_sqrt_jet(t: Jet1) -> Result<Jet1, ChartArithErr> {
    let lo = t.a.x - t.a.r;
    let hi = t.a.x + t.a.r;
    if lo <= 0 {
        return Err(ChartArithErr::Arith(
            "root radical unresolved on full square: subdivide".to_string(),
        ));
    }
    let q_big = BigInt::from(BALL_Q);
    let ql = &q_big * BigInt::from(lo);
    let qh = &q_big * BigInt::from(hi);
    let l = ql
        .sqrt()
        .to_i128()
        .ok_or_else(|| ChartArithErr::Arith("real_sqrt lo overflow".to_string()))?;
    let h_raw = qh.sqrt();
    let h_adj = if &h_raw * &h_raw < qh {
        h_raw + BigInt::one()
    } else {
        h_raw
    };
    let h = h_adj
        .to_i128()
        .ok_or_else(|| ChartArithErr::Arith("real_sqrt hi overflow".to_string()))?;
    let m = div_floor_i128(h + l, 2);
    let value = Ball::new(m, 0, (h - m).max(m - l))?;
    let d = t.d.div(value)?.over(2)?;
    let dd = t.dd.sub(d.mul(d)?.scale(2)?)?.div(value.scale(2)?)?;
    Ok(Jet1 { a: value, d, dd })
}

/// Matches `chart/curvature_chart.py::root_pair`.
pub(crate) fn root_pair_jet(z: Jet1, x: Jet1) -> Result<(Jet1, Jet1), ChartArithErr> {
    let rad = Jet1::constant(Ball::ONE).add(x.mul(x)?.neg())?;
    let s = real_sqrt_jet(rad)?;
    let i_s = Jet1::constant(Ball::IMAG).mul(s)?;
    let plus = z.mul(x.add(i_s)?)?;
    let minus = z.mul(x.add(i_s.neg())?)?;
    Ok((plus, minus))
}

/// Matches `chart/curvature_chart.py::imask` (`true` = impossible/masked, `false` = possible).
pub(crate) fn imask_is_impossible(base: &PreparedChart, min_radius: Option<&BigRational>) -> bool {
    let ab = base.alpha.a;
    let bx1 = ab.x + ab.r;
    let by0 = ab.y - ab.r;
    let by1 = ab.y + ab.r;
    if bx1 < 0 || by1 < 0 {
        return true;
    }
    if by0 > 0 {
        let lhs = BigInt::from(bx1) * BigInt::from(bx1);
        let rhs = BigInt::from(3u32) * BigInt::from(by0) * BigInt::from(by0);
        if lhs < rhs {
            return true;
        }
    }
    if let Some(mr) = min_radius {
        if !mr.is_zero() {
            let lhs = BigInt::from(ab.upper()) * mr.denom();
            let rhs = BigInt::from(BALL_Q) * mr.numer();
            if lhs < rhs {
                return true;
            }
        }
    }
    if 3 * base.det.a.upper() < ab.lower() {
        return true;
    }
    if base.x.a.lower().min(base.y.a.lower()) > BALL_Q {
        return true;
    }
    for xj in [base.x, base.y] {
        if xj.a.lower() * 1000 > 606 * BALL_Q {
            return true;
        }
    }
    let (p, q) = match root_pair_jet(base.z, base.x) {
        Ok(pair) => pair,
        Err(_) => return false,
    };
    let (r, s) = match root_pair_jet(base.w, base.y) {
        Ok(pair) => pair,
        Err(_) => return false,
    };
    for (left, right) in [(p, base.a), (q, base.a), (base.c, r), (base.c, s)] {
        if let Ok(diff_a) = left.a.sub(right.a) {
            if let Ok(diff) = ab.conj().mul(diff_a) {
                if diff.x - diff.r > 0 {
                    return true;
                }
            }
        }
    }
    false
}

/// Matches `chart/curvature_chart.py::classify` (`true` = impossible/masked).
pub(crate) fn classify_impossible(
    u: &BigRational,
    v: &BigRational,
    side: &BigRational,
    min_radius: Option<&BigRational>,
) -> Result<bool, ChartArithErr> {
    let base = prepared_chart(u, v, side, 0)?;
    Ok(imask_is_impossible(&base, min_radius))
}

/// Compute the upper-triangle 21x21 entries `(i, j, val)` shared by `curvature_chart` and `curvature_tight`.
fn chart_hessian_entries(args: &PreparedChart) -> Result<Vec<(usize, usize, Ball)>, ChartArithErr> {
    let w3 = Ball::w3();
    let mut rows = [[Jet1::ZERO; 3]; 2];
    for (idx, (unit, marked, x)) in [(args.z, args.a, args.x), (args.w, args.c, args.y)]
        .iter()
        .enumerate()
    {
        let (_, rminus) = root_pair_jet(*unit, *x)?;
        let coeff = [Jet1::constant(Ball::ONE), marked.conj(), rminus];
        for k in 0..3 {
            let mut acc = Jet1::ZERO;
            for j in 0..3 {
                acc = acc.add(coeff[j].mul(Jet1::constant(w3[(j * k) % 3]))?)?;
            }
            rows[idx][k] = acc;
        }
    }
    let aa = rows[0];
    let cc = rows[1];
    let seeds = [
        [
            aa[0],
            aa[1],
            aa[2],
            cc[0].conj(),
            cc[1].conj(),
            cc[2].conj(),
        ],
        [
            cc[0],
            cc[1],
            cc[2],
            aa[0].conj().neg(),
            aa[1].conj().neg(),
            aa[2].conj().neg(),
        ],
    ];
    let mut products = [[Jet1::ZERO; 21]; 2];
    for s_idx in 0..2 {
        for (p_idx, &(i, j)) in PAIRS_21.iter().enumerate() {
            products[s_idx][p_idx] = seeds[s_idx][i].mul(seeds[s_idx][j])?;
        }
    }
    let mut phi = [Jet1::ZERO; 3];
    for k in 0..3 {
        let p = aa[k].mul(cc[k])?;
        phi[k] = p.conj().mul(p.inv()?)?.neg();
    }
    let rt2 = Ball::rt2();
    let mut entries = Vec::with_capacity(84);
    for (i, &(m, n)) in PAIRS_21.iter().enumerate() {
        for j in i..21 {
            let (k, l) = PAIRS_21[j];
            if (m + n) % 3 != (k + l) % 3 {
                continue;
            }
            let mut d = Ball::ZERO;
            for values in &products {
                let left = values[i];
                let right = values[j];
                let term = left
                    .dd
                    .mul(right.a.conj())?
                    .add(left.d.mul(right.d.conj())?.scale(2)?)?
                    .add(left.a.mul(right.dd.conj())?)?;
                d = d.add(term)?;
            }
            d = d.over(324)?;
            if m != n {
                d = d.mul(rt2)?;
            }
            if k != l {
                d = d.mul(rt2)?;
            }
            if m == n && k == l && k == m + 3 {
                d = d.add(phi[m].dd.conj().over(6)?)?;
            }
            entries.push((i, j, d));
        }
    }
    Ok(entries)
}

/// Row-sum second-derivative bound (`curvature_chart.py::second_bound`).
pub(crate) fn second_bound_rows(args: &PreparedChart) -> Result<i128, ChartArithErr> {
    let entries = chart_hessian_entries(args)?;
    let mut sums = [0i128; 21];
    for (i, j, d) in entries {
        let u = d.upper();
        sums[i] += u;
        if i != j {
            sums[j] += u;
        }
    }
    Ok(sums.into_iter().max().unwrap_or(0))
}

/// Row-sum enclosure `(M_uu, M_vv)` matching `curvature_chart.py::enclosure(..., mask=False)`.
pub(crate) fn enclosure_rows(
    u: &BigRational,
    v: &BigRational,
    side: &BigRational,
) -> Result<(i128, i128), ChartArithErr> {
    let a0 = prepared_chart(u, v, side, 0)?;
    let a1 = prepared_chart(u, v, side, 1)?;
    Ok((second_bound_rows(&a0)?, second_bound_rows(&a1)?))
}

/// Hermitian matrix squaring for 7x7 exact `BigInt` matrices (`curvature_tight.py::square`).
fn hermitian_square_bigint(mat: &[Vec<(BigInt, BigInt)>]) -> Vec<Vec<(BigInt, BigInt)>> {
    let n = mat.len();
    let mut out = vec![vec![(BigInt::zero(), BigInt::zero()); n]; n];
    for i in 0..n {
        for j in i..n {
            let mut re = BigInt::zero();
            let mut im = BigInt::zero();
            for k in 0..n {
                let (ref x, ref y) = mat[i][k];
                let (ref z, ref w) = mat[j][k];
                re += x * z + y * w;
                im += y * z - x * w;
            }
            out[i][j] = (re.clone(), im.clone());
            out[j][i] = (re, -im);
        }
    }
    out
}

/// Tighter spectral 4th-power bound (`curvature_tight.py::bound`).
pub(crate) fn second_bound_spectral(args: &PreparedChart) -> Result<i128, ChartArithErr> {
    let entries = chart_hessian_entries(args)?;
    let mut grid = [[Ball::ZERO; 21]; 21];
    for (i, j, b) in entries {
        grid[i][j] = b;
        grid[j][i] = b.conj();
    }

    let mut best = 0i128;
    for charge in 0..3 {
        let ids: Vec<usize> = PAIRS_21
            .iter()
            .enumerate()
            .filter(|(_, &(a, b))| (a + b) % 3 == charge)
            .map(|(idx, _)| idx)
            .collect();
        let m = ids.len();
        let mut rad = vec![0i128; m];
        let mut full = vec![0i128; m];
        let mut mid = vec![vec![(BigInt::zero(), BigInt::zero()); m]; m];

        for i in 0..m {
            let k = ids[i];
            for j in i..m {
                let l = ids[j];
                let t = grid[k][l];
                let tx = BigInt::from(t.x);
                let ty = if i != j {
                    BigInt::from(t.y)
                } else {
                    BigInt::zero()
                };
                mid[i][j] = (tx.clone(), ty.clone());
                mid[j][i] = (tx, -ty);
                let u = t.upper();
                rad[i] += t.r;
                full[i] += u;
                if i != j {
                    rad[j] += t.r;
                    full[j] += u;
                }
            }
        }
        let c2 = hermitian_square_bigint(&mid);
        let c4 = hermitian_square_bigint(&c2);
        let mut hy = BigInt::zero();
        for row in &c4 {
            let mut row_sum = BigInt::zero();
            for (x, y) in row {
                let norm2 = x * x + y * y;
                let root = ceil_sqrt_bigint(&norm2).map_err(ChartArithErr::Arith)?;
                row_sum += root;
            }
            if row_sum > hy {
                hy = row_sum;
            }
        }
        let r1 = ceil_sqrt_bigint(&hy).map_err(ChartArithErr::Arith)?;
        let r2 = ceil_sqrt_bigint(&r1)
            .map_err(ChartArithErr::Arith)?
            .to_i128()
            .ok_or_else(|| ChartArithErr::Arith("spectral root overflow".to_string()))?;
        let max_full = full.into_iter().max().unwrap_or(0);
        let max_rad = rad.into_iter().max().unwrap_or(0);
        let val = max_full.min(max_rad + r2);
        if val > best {
            best = val;
        }
    }
    Ok(best)
}

/// Spectral enclosure `(M_uu, M_vv)` matching `curvature_tight.py::enclosure(..., mask=False)`.
pub(crate) fn enclosure_spectral(
    u: &BigRational,
    v: &BigRational,
    side: &BigRational,
) -> Result<(i128, i128), ChartArithErr> {
    let a0 = prepared_chart(u, v, side, 0)?;
    let a1 = prepared_chart(u, v, side, 1)?;
    Ok((second_bound_spectral(&a0)?, second_bound_spectral(&a1)?))
}
