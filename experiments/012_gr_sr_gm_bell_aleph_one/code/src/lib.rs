//! Exact rational and finite algebraic verifiers for
//! `experiments/012_gr_sr_gm_bell_aleph_one/paper.md` and the
//! `nemotron_ultra_output.md` OP-3.5 / OP-06–OP-10 integration.
//!
//! Scope: finite arithmetic and algebraic checks only (`AuthorityEffect: None`).
//! No external crates (`std` only).

use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Reduced exact rational `num / den` with `den > 0`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct Rat {
    num: i128,
    den: i128,
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Both denominators are strictly positive by construction.
        (self.num * other.den).cmp(&(other.num * self.den))
    }
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

impl Rat {
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    pub const ONE: Rat = Rat { num: 1, den: 1 };

    pub fn new(num: i128, den: i128) -> Result<Self, &'static str> {
        if den == 0 {
            return Err("division by zero in Rat::new");
        }
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd_i128(n, d);
        Ok(Self {
            num: n / g,
            den: d / g,
        })
    }

    pub fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn num(self) -> i128 {
        self.num
    }

    pub fn den(self) -> i128 {
        self.den
    }

    pub fn abs(self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den,
        }
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl Add for Rat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den + rhs.num * self.den, self.den * rhs.den)
            .expect("non-zero denominators")
    }
}

impl Sub for Rat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den - rhs.num * self.den, self.den * rhs.den)
            .expect("non-zero denominators")
    }
}

impl Mul for Rat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.num, self.den * rhs.den).expect("non-zero denominators")
    }
}

impl Div for Rat {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den, self.den * rhs.num).expect("non-zero divisor")
    }
}

impl Neg for Rat {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            num: -self.num,
            den: self.den,
        }
    }
}

/// Directed stationary affine comparison `F_{ij}(x) = R_{ij} * x + b_{ij}`
/// with `R_{ij} = a_j / a_i` (`I.5` / `OP-06`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RswEdge {
    pub r_ij: Rat,
    pub s_ij: Rat,
    pub w_ij: Rat,
}

impl RswEdge {
    /// Compute `(R_ij, S_ij, W_ij)` from unit scales `(a_i, a_j)` and offsets `(b_ij, b_ji)`.
    pub fn from_affine(a_i: Rat, a_j: Rat, b_ij: Rat, b_ji: Rat) -> Result<Self, &'static str> {
        if a_i.is_zero() || a_j.is_zero() {
            return Err("unit scale must be nonzero");
        }
        let r_ij = a_j / a_i;
        let d_ij = b_ij / a_j;
        let d_ji = b_ji / a_i;
        let two = Rat::from_int(2);
        let s_ij = (d_ij + d_ji) / two;
        let w_ij = (d_ij - d_ji) / two;
        Ok(Self { r_ij, s_ij, w_ij })
    }
}

/// Apply normalized origin gauge shift `u_i = h_i / a_i`:
/// `b_{ij}' = b_{ij} + a_j (u_j - u_i)` so that `d_{ij}' = d_{ij} + u_j - u_i`
/// and `d_{ji}' = d_{ji} + u_i - u_j`, preserving `R_{ij}`, `S_{ij}`, and cycle sums of `W_{ij}`.
pub fn apply_origin_gauge(
    a_i: Rat,
    a_j: Rat,
    b_ij: Rat,
    b_ji: Rat,
    u_i: Rat,
    u_j: Rat,
) -> Result<RswEdge, &'static str> {
    let b_ij_prime = b_ij + a_j * (u_j - u_i);
    let b_ji_prime = b_ji + a_i * (u_i - u_j);
    RswEdge::from_affine(a_i, a_j, b_ij_prime, b_ji_prime)
}

/// Check exact slope holonomy `prod R_e == 1` along a closed cycle.
pub fn slope_cycle_holonomy(slopes: &[Rat]) -> Rat {
    slopes.iter().copied().fold(Rat::ONE, |acc, r| acc * r)
}

/// Antisymmetric cycle sum `Omega(gamma) = sum W_e`.
pub fn cycle_antisym_sum(ws: &[Rat]) -> Rat {
    ws.iter().copied().fold(Rat::ZERO, |acc, w| acc + w)
}

/// Exact relay-dominance gap `W_13 - required_min` for the `OP-06` witness.
pub fn relay_dominance_residual(w_13: Rat, required_min: Rat) -> Rat {
    w_13 - required_min
}

/// Bilinear lift `B^(o)_{ij} = (D_{oi}^2 + D_{oj}^2 - D_{ij}^2) / 2` (`I.6` / `A-05`).
pub fn bilinear_lift(d_oi_sq: Rat, d_oj_sq: Rat, d_ij_sq: Rat) -> Rat {
    (d_oi_sq + d_oj_sq - d_ij_sq) / Rat::from_int(2)
}

/// Determinant of a 2x2 exact rational matrix.
pub fn det2(a: Rat, b: Rat, c: Rat, d: Rat) -> Rat {
    a * d - b * c
}

/// Exact second difference `q_2 - 2 q_1 + q_0` (`EXP-09` / `A-16`).
pub fn second_difference(q0: Rat, q1: Rat, q2: Rat) -> Rat {
    q2 - Rat::from_int(2) * q1 + q0
}

/// Exact rational corrected twirled acceleration squared at closest approach `t = t_*`
/// (`OP-07`), given `v`, `b`, `sin_theta`, `cos_theta`.
pub fn twirled_accel_sq_at_closest(
    v: Rat,
    b: Rat,
    sin_theta: Rat,
    cos_theta: Rat,
) -> Result<Rat, &'static str> {
    if b.is_zero() || sin_theta.is_zero() {
        return Err("b and sin_theta must be nonzero");
    }
    let v4 = v * v * v * v;
    let b2 = b * b;
    let term = cos_theta * cos_theta + Rat::ONE / (sin_theta * sin_theta);
    Ok((v4 / b2) * term)
}

/// Exact CHSH value `S = E_00 + E_01 + E_10 - E_11`.
pub fn chsh_value(e00: Rat, e01: Rat, e10: Rat, e11: Rat) -> Rat {
    e00 + e01 + e10 - e11
}

/// Maximum `|S|` over all 16 deterministic local assignments `(a0, a1, b0, b1) in {-1, +1}^4`
/// (`T-Q-01` / `A-20`).
pub fn max_deterministic_chsh() -> i128 {
    let vals = [-1_i128, 1_i128];
    let mut max_abs = 0_i128;
    for &a0 in &vals {
        for &a1 in &vals {
            for &b0 in &vals {
                for &b1 in &vals {
                    let s = a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1;
                    if s.abs() > max_abs {
                        max_abs = s.abs();
                    }
                }
            }
        }
    }
    max_abs
}

/// Exact minimum negative mass `N*(S) = (S - 2) / 4` on the isotropic CHSH family
/// for `S in [2, 4]` (`T-Q-02` / `A-21`).
pub fn isotropic_signed_mass_min(s: Rat) -> Result<Rat, &'static str> {
    let two = Rat::from_int(2);
    let four = Rat::from_int(4);
    if s < two || s > four {
        return Err("S must lie in [2, 4] for isotropic infeasible family formula");
    }
    Ok((s - two) / four)
}

/// Algebraic `J_0` tidal-phase residual `Delta(k1, k2) = (2 P1 - 1)^2 - (2 P2 - 1)^2`
/// (`OP-3.5` / `OP-09`).
pub fn j0_algebraic_residual(p1: Rat, p2: Rat) -> Rat {
    let two = Rat::from_int(2);
    let c1 = two * p1 - Rat::ONE;
    let c2 = two * p2 - Rat::ONE;
    c1 * c1 - c2 * c2
}

/// Exact prediction for `P_+(k=2)` under `phi = delta * k` with `V = 1, phi_0 = 0`,
/// given observed `P_+(k=1)` (via Chebyshev double-angle `cos(2*delta) = 2*cos^2(delta) - 1`).
pub fn j_delta_predict_k2(p_at_1: Rat) -> Rat {
    let two = Rat::from_int(2);
    let cos_d = two * p_at_1 - Rat::ONE;
    let cos_2d = two * cos_d * cos_d - Rat::ONE;
    (Rat::ONE + cos_2d) / two
}

/// Return true if two exact records satisfy the `J_delta` three-point test
/// (`P_+(0)=1`, `P_+(1)`, `P_+(2)` under `V=1, phi_0=0`).
pub fn j_delta_consistent_k012(p0: Rat, p1: Rat, p2: Rat) -> bool {
    p0 == Rat::ONE && p2 == j_delta_predict_k2(p1)
}
