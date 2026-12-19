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

/// PR-box conditional probability `p(a, b | x, y) = 1/2` if `(a ^ b) == (x & y)` else `0`.
pub fn pr_box_prob(a: u8, b: u8, x: u8, y: u8) -> Rat {
    assert!(a <= 1 && b <= 1 && x <= 1 && y <= 1, "binary inputs/outputs required");
    if (a ^ b) == (x & y) {
        Rat::new(1, 2).expect("nonzero denominator")
    } else {
        Rat::ZERO
    }
}

/// Verify nonnegativity, normalization, and Alice/Bob no-signaling equations
/// for any binary bipartite behavior `p(a, b | x, y)`.
pub fn verify_no_signaling<F>(prob_fn: F) -> bool
where
    F: Fn(u8, u8, u8, u8) -> Rat,
{
    for x in 0..=1 {
        for y in 0..=1 {
            let mut sum = Rat::ZERO;
            for a in 0..=1 {
                for b in 0..=1 {
                    let p = prob_fn(a, b, x, y);
                    if p < Rat::ZERO {
                        return false;
                    }
                    sum = sum + p;
                }
            }
            if sum != Rat::ONE {
                return false;
            }
        }
    }
    for x in 0..=1 {
        for a in 0..=1 {
            let m0 = prob_fn(a, 0, x, 0) + prob_fn(a, 1, x, 0);
            let m1 = prob_fn(a, 0, x, 1) + prob_fn(a, 1, x, 1);
            if m0 != m1 {
                return false;
            }
        }
    }
    for y in 0..=1 {
        for b in 0..=1 {
            let m0 = prob_fn(0, b, 0, y) + prob_fn(1, b, 0, y);
            let m1 = prob_fn(0, b, 1, y) + prob_fn(1, b, 1, y);
            if m0 != m1 {
                return false;
            }
        }
    }
    true
}

/// Exact signed global weight for the PR box (`paper.md` line 1407, Stage 6 Countermodel #2):
/// `q(a0, a1, b0, b1) = (1 + a0*b0 + a0*b1 + a1*b0 - a1*b1) / 16` for inputs in `{-1, +1}`.
pub fn pr_signed_weight(a0: i128, a1: i128, b0: i128, b1: i128) -> Rat {
    assert!(
        (a0 == -1 || a0 == 1) && (a1 == -1 || a1 == 1) && (b0 == -1 || b0 == 1) && (b1 == -1 || b1 == 1),
        "PR signed weight expects values in {{-1, +1}}"
    );
    Rat::new(1 + a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1, 16).expect("nonzero denominator")
}

/// Symmetric triangle relay bound `min(S12+S23-S13, S12+S13-S23, S23+S13-S12)` (`EXP-04`).
pub fn exp04_triangle_relay_bound(s12: Rat, s13: Rat, s23: Rat) -> Rat {
    let e1 = s12 + s23 - s13;
    let e2 = s12 + s13 - s23;
    let e3 = s23 + s13 - s12;
    e1.min(e2).min(e3)
}

/// Exact `CM-P-03` 5-ship hidden-null derivation outcome.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CmP03Result {
    pub b24: Rat,
    pub b34: Rat,
    pub b25: Rat,
    pub b35: Rat,
    pub rho4: Rat,
    pub rho5: Rat,
    pub b45_pred: Rat,
    pub d45_sq_pred: Rat,
    pub b45_obs: Rat,
    pub delta45: Rat,
    pub residual_block_det: Rat,
}

/// Compute the full `CM-P-03` hidden-null derivation from base `(D12^2, D13^2, D23^2) = (9, 16, 25)`,
/// Ship 4 `(25, 16, 9)`, Ship 5 `(25, 16, 73)`, and observed `D45^2 = 62`.
pub fn cm_p03_predicted_d45_sq() -> CmP03Result {
    let d12_sq = Rat::from_int(9);
    let d13_sq = Rat::from_int(16);
    let d14_sq = Rat::from_int(25);
    let d24_sq = Rat::from_int(16);
    let d34_sq = Rat::from_int(9);
    let d15_sq = Rat::from_int(25);
    let d25_sq = Rat::from_int(16);
    let d35_sq = Rat::from_int(73);
    let d45_sq_obs = Rat::from_int(62);

    let b22 = d12_sq;
    let b33 = d13_sq;
    let b24 = bilinear_lift(d12_sq, d14_sq, d24_sq);
    let b34 = bilinear_lift(d13_sq, d14_sq, d34_sq);
    let b25 = bilinear_lift(d12_sq, d15_sq, d25_sq);
    let b35 = bilinear_lift(d13_sq, d15_sq, d35_sq);

    let rho4 = d14_sq - (b24 * b24 / b22 + b34 * b34 / b33);
    let rho5 = d15_sq - (b25 * b25 / b22 + b35 * b35 / b33);

    let b45_pred = b24 * b25 / b22 + b34 * b35 / b33;
    let d45_sq_pred = d14_sq + d15_sq - Rat::from_int(2) * b45_pred;
    let b45_obs = bilinear_lift(d14_sq, d15_sq, d45_sq_obs);
    let delta45 = b45_obs - b45_pred;
    let residual_block_det = det2(rho4, delta45, delta45, rho5);

    CmP03Result {
        b24,
        b34,
        b25,
        b35,
        rho4,
        rho5,
        b45_pred,
        d45_sq_pred,
        b45_obs,
        delta45,
        residual_block_det,
    }
}

/// Exact squared centered round-trip delay `L(m)^2 = 4 * (v^2 m^2 + b^2)` (`T-SR-03`).
pub fn centered_roundtrip_delay_sq(v: Rat, b: Rat, m: Rat) -> Rat {
    Rat::from_int(4) * (v * v * m * m + b * b)
}

/// Inertial bearing at closest approach `t = t_*`: `(0, 1, 0)` (`OP-07`).
pub fn bearing_inertial_closest() -> [Rat; 3] {
    [Rat::ZERO, Rat::ONE, Rat::ZERO]
}

/// Twirled bearing at closest approach `t = t_*` (`s = 0`): `(sin_theta, 0, cos_theta)` (`OP-07`).
pub fn bearing_twirled_closest(sin_theta: Rat, cos_theta: Rat) -> [Rat; 3] {
    [sin_theta, Rat::ZERO, cos_theta]
}

/// Exact 2x2 Kronecker product `a ⊗ b` returning a 4x4 `Rat` matrix.
pub fn kron2(a: &[[Rat; 2]; 2], b: &[[Rat; 2]; 2]) -> [[Rat; 4]; 4] {
    let mut out = [[Rat::ZERO; 4]; 4];
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                for l in 0..2 {
                    out[2 * i + k][2 * j + l] = a[i][j] * b[k][l];
                }
            }
        }
    }
    out
}

/// Exact trace `Tr(a * b)` for 4x4 `Rat` matrices.
pub fn trace_prod4(a: &[[Rat; 4]; 4], b: &[[Rat; 4]; 4]) -> Rat {
    let mut sum = Rat::ZERO;
    for i in 0..4 {
        for k in 0..4 {
            sum = sum + a[i][k] * b[k][i];
        }
    }
    sum
}

/// Exact trace `Tr(a)` for a 4x4 `Rat` matrix.
pub fn trace4(a: &[[Rat; 4]; 4]) -> Rat {
    a[0][0] + a[1][1] + a[2][2] + a[3][3]
}

/// Real symmetric `Y ⊗ Y` matrix over `Rat`: entries `(0,3)=-1, (1,2)=1, (2,1)=1, (3,0)=-1`.
pub fn y_kron_y() -> [[Rat; 4]; 4] {
    let z = Rat::ZERO;
    let p = Rat::ONE;
    let m = -Rat::ONE;
    [
        [z, z, z, m],
        [z, z, p, z],
        [z, p, z, z],
        [m, z, z, z],
    ]
}

/// Three-point linear-phase second difference `p1 + p3 - 2*p2` (`OP-09`).
pub fn phase_second_diff(p1: Rat, p2: Rat, p3: Rat) -> Rat {
    p1 + p3 - Rat::from_int(2) * p2
}

/// Return true if `|residual| > 2 * max_step_drift`, rejecting the bounded-drift class (`OP-09`).
pub fn rejects_bounded_drift(residual: Rat, max_step_drift: Rat) -> bool {
    residual.abs() > Rat::from_int(2) * max_step_drift
}

/// Unrestricted drift value reproducing any observed value from a given baseline (`OP-09`).
pub fn unbounded_drift_fit(target_obs: Rat, baseline: Rat) -> Rat {
    target_obs - baseline
}

/// Exact 2x2 integer matrix representing a planar transport holonomy (`OP-10`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Mat2(pub [[i128; 2]; 2]);

impl Mat2 {
    pub const ID2: Mat2 = Mat2([[1, 0], [0, 1]]);
    pub const ROT90: Mat2 = Mat2([[0, -1], [1, 0]]);

    pub fn apply(self, v: [i128; 2]) -> [i128; 2] {
        [
            self.0[0][0] * v[0] + self.0[0][1] * v[1],
            self.0[1][0] * v[0] + self.0[1][1] * v[1],
        ]
    }
}

/// Joint one-loop record: transported-direction holonomy and phase in units of `pi / 4` (`OP-10`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OneLoopRecord {
    pub holonomy: Mat2,
    pub phase_quarter_pi: i128,
}

pub fn op10_metric_record() -> OneLoopRecord {
    OneLoopRecord {
        holonomy: Mat2::ROT90,
        phase_quarter_pi: 1,
    }
}

pub fn op10_fixed_flat_record() -> OneLoopRecord {
    OneLoopRecord {
        holonomy: Mat2::ID2,
        phase_quarter_pi: 0,
    }
}

pub fn op10_flat_with_drift_record(drift_quarter_pi: i128) -> OneLoopRecord {
    OneLoopRecord {
        holonomy: Mat2::ID2,
        phase_quarter_pi: drift_quarter_pi,
    }
}

pub fn op10_adjustable_flat_record(q_holonomy: Mat2, q_phase: i128) -> OneLoopRecord {
    OneLoopRecord {
        holonomy: q_holonomy,
        phase_quarter_pi: q_phase,
    }
}
