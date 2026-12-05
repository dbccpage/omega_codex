//! Hermetic zero-float Rust kernels for the Witnessed Difference Programme (WDP)
//! and Projection Obstruction (PO) calculus.
//!
//! All arithmetic is exact over `i128` and reduced rational pairs `ExactRat`,
//! with 256-bit wide cross-multiplication in `ExactRat::cmp` and checked overflow guards.

use std::collections::BTreeMap;
use std::fmt;

pub const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

pub const fn gcd_i128(a: i128, b: i128) -> i128 {
    let g = gcd_u128(a.unsigned_abs(), b.unsigned_abs());
    g as i128
}

/// Exact 256-bit unsigned multiplication `(hi, lo)` of two `u128` values.
pub const fn u128_mul_wide(x: u128, y: u128) -> (u128, u128) {
    let mask = 0xFFFF_FFFF_FFFF_FFFFu128;
    let x_lo = x & mask;
    let x_hi = x >> 64;
    let y_lo = y & mask;
    let y_hi = y >> 64;

    let p0 = x_lo * y_lo;
    let p1 = x_lo * y_hi;
    let p2 = x_hi * y_lo;
    let p3 = x_hi * y_hi;

    let mid = (p0 >> 64) + (p1 & mask) + (p2 & mask);
    let lo = (p0 & mask) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

/// Exact 256-bit signed multiplication `(hi, lo)` in two's complement so tuple ordering matches mathematical order.
pub const fn i128_mul_wide(a: i128, b: i128) -> (i128, u128) {
    if a == 0 || b == 0 {
        return (0, 0);
    }
    let (u_hi, u_lo) = u128_mul_wide(a.unsigned_abs(), b.unsigned_abs());
    if (a < 0) == (b < 0) {
        (u_hi as i128, u_lo)
    } else {
        let (neg_lo, borrow) = (!u_lo).overflowing_add(1);
        let neg_hi = (!u_hi).wrapping_add(if borrow { 1 } else { 0 }) as i128;
        (neg_hi, neg_lo)
    }
}

/// Exact reduced rational number `num / den` with `den > 0` and `gcd(num, den) = 1`.
///
/// The fields are private to this crate, so outside it every value comes from
/// [`ExactRat::new`] (which reduces and refuses a zero denominator), [`ExactRat::new_reduced`]
/// or the integer constructors; derived `Eq` and `Hash` on the fields then agree with the
/// cross-multiplied `Ord`. Read the parts with [`ExactRat::num`] and [`ExactRat::den`]. Code
/// inside the crate can still build a raw value; its tests do so on purpose to exercise the
/// validators that refuse malformed values.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExactRat {
    num: i128,
    den: i128,
}

impl ExactRat {
    /// The numerator of the reduced form.
    pub const fn num(&self) -> i128 {
        self.num
    }

    /// The denominator of the reduced form; always positive.
    pub const fn den(&self) -> i128 {
        self.den
    }

    /// A literal already in lowest terms with a positive denominator, for constants. Panics
    /// (a compile error when evaluated in a `const`) if `den <= 0`, `num == i128::MIN` or
    /// `gcd(num, den) != 1`.
    pub const fn new_reduced(num: i128, den: i128) -> Self {
        assert!(den > 0 && num != i128::MIN && gcd_i128(num, den) == 1, "ExactRat::new_reduced needs lowest terms and den > 0");
        Self { num, den }
    }

    pub fn new(num: i128, den: i128) -> Result<Self, &'static str> {
        if den == 0 {
            return Err("zero denominator refused");
        }
        if num == i128::MIN || den == i128::MIN {
            return Err("i128::MIN overflow refused");
        }
        let sign: i128 = if den < 0 { -1 } else { 1 };
        let n = num.checked_mul(sign).ok_or("numerator sign flip overflow refused")?;
        let d = den.checked_mul(sign).ok_or("denominator sign flip overflow refused")?;
        let g = gcd_i128(n, d);
        Ok(Self {
            num: n / g,
            den: d / g,
        })
    }

    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub const fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    pub const fn one() -> Self {
        Self { num: 1, den: 1 }
    }

    pub fn checked_abs(self) -> Result<Self, &'static str> {
        if self.num == i128::MIN || self.den <= 0 {
            return Err("rational abs overflow or invalid denominator refused");
        }
        Ok(Self {
            num: self.num.abs(),
            den: self.den,
        })
    }

    pub fn abs(self) -> Self {
        self.checked_abs().expect("ExactRat::abs overflow")
    }

    pub fn checked_add(self, other: Self) -> Result<Self, &'static str> {
        if self.den <= 0 || other.den <= 0 {
            return Err("non-positive denominator refused");
        }
        if self.num == i128::MIN || other.num == i128::MIN || self.den == i128::MIN || other.den == i128::MIN {
            return Err("i128::MIN overflow refused");
        }
        let g = gcd_i128(self.den, other.den);
        let d1 = self.den / g;
        let d2 = other.den / g;
        let t1 = self.num.checked_mul(d2).ok_or("rational addition overflow refused")?;
        let t2 = other.num.checked_mul(d1).ok_or("rational addition overflow refused")?;
        let num = t1.checked_add(t2).ok_or("rational addition overflow refused")?;
        let den = d1.checked_mul(other.den).ok_or("rational addition overflow refused")?;
        Self::new(num, den)
    }

    pub fn checked_sub(self, other: Self) -> Result<Self, &'static str> {
        if self.den <= 0 || other.den <= 0 {
            return Err("non-positive denominator refused");
        }
        if self.num == i128::MIN || other.num == i128::MIN || self.den == i128::MIN || other.den == i128::MIN {
            return Err("i128::MIN overflow refused");
        }
        let g = gcd_i128(self.den, other.den);
        let d1 = self.den / g;
        let d2 = other.den / g;
        let t1 = self.num.checked_mul(d2).ok_or("rational subtraction overflow refused")?;
        let t2 = other.num.checked_mul(d1).ok_or("rational subtraction overflow refused")?;
        let num = t1.checked_sub(t2).ok_or("rational subtraction overflow refused")?;
        let den = d1.checked_mul(other.den).ok_or("rational subtraction overflow refused")?;
        Self::new(num, den)
    }

    pub fn checked_mul(self, other: Self) -> Result<Self, &'static str> {
        if self.den <= 0 || other.den <= 0 {
            return Err("non-positive denominator refused");
        }
        if self.num == i128::MIN || other.num == i128::MIN || self.den == i128::MIN || other.den == i128::MIN {
            return Err("i128::MIN overflow refused");
        }
        let g1 = gcd_i128(self.num, other.den);
        let g2 = gcd_i128(other.num, self.den);
        let n1 = self.num / g1;
        let d2 = other.den / g1;
        let n2 = other.num / g2;
        let d1 = self.den / g2;
        let num = n1.checked_mul(n2).ok_or("rational multiplication overflow refused")?;
        let den = d1.checked_mul(d2).ok_or("rational multiplication overflow refused")?;
        Self::new(num, den)
    }

    pub fn checked_div(self, other: Self) -> Result<Self, &'static str> {
        if other.num == 0 {
            return Err("division by zero rational refused");
        }
        if self.num == i128::MIN || other.num == i128::MIN || self.den == i128::MIN || other.den == i128::MIN {
            return Err("i128::MIN overflow refused");
        }
        let inv = Self::new(other.den, other.num)?;
        self.checked_mul(inv)
    }

    pub fn add(self, other: Self) -> Self {
        self.checked_add(other).expect("rational addition overflow")
    }

    pub fn sub(self, other: Self) -> Self {
        self.checked_sub(other).expect("rational subtraction overflow")
    }

    pub fn mul(self, other: Self) -> Self {
        self.checked_mul(other).expect("rational multiplication overflow")
    }

    pub fn div(self, other: Self) -> Result<Self, &'static str> {
        self.checked_div(other)
    }
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let lhs = i128_mul_wide(self.num, other.den);
        let rhs = i128_mul_wide(other.num, self.den);
        lhs.cmp(&rhs)
    }
}

impl fmt::Debug for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

/// Directed edge `(u, v)` on a finite vertex carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DirectedEdge(pub usize, pub usize);

/// Oriented triangle `(u, v, w)` with boundary `(u,v) + (v,w) - (u,w)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OrientedTriangle(pub usize, pub usize, pub usize);

/// Discrete 2-complex supporting exact rational 0-cochains, 1-cochains, and 2-cochains.
#[derive(Clone, Debug)]
pub struct FiniteComplex2D {
    pub num_vertices: usize,
    pub edges: Vec<DirectedEdge>,
    pub triangles: Vec<OrientedTriangle>,
}

impl FiniteComplex2D {
    pub fn new(
        num_vertices: usize,
        edges: Vec<DirectedEdge>,
        triangles: Vec<OrientedTriangle>,
    ) -> Result<Self, &'static str> {
        if num_vertices == 0 {
            return Err("empty vertex carrier refused");
        }
        for &DirectedEdge(u, v) in &edges {
            if u >= num_vertices || v >= num_vertices || u == v {
                return Err("invalid or degenerate edge refused");
            }
        }
        for &OrientedTriangle(u, v, w) in &triangles {
            if u >= num_vertices || v >= num_vertices || w >= num_vertices {
                return Err("triangle vertex out of bounds refused");
            }
            if !edges.contains(&DirectedEdge(u, v))
                || !edges.contains(&DirectedEdge(v, w))
                || !edges.contains(&DirectedEdge(u, w))
            {
                return Err("triangle missing boundary edge refused");
            }
        }
        Ok(Self {
            num_vertices,
            edges,
            triangles,
        })
    }

    /// Coboundary `d0(f)(u, v) = f(v) - f(u)`.
    pub fn coboundary_d0(
        &self,
        f: &[ExactRat],
    ) -> Result<BTreeMap<DirectedEdge, ExactRat>, &'static str> {
        if f.len() != self.num_vertices {
            return Err("0-cochain length mismatch");
        }
        let mut out = BTreeMap::new();
        for &e @ DirectedEdge(u, v) in &self.edges {
            out.insert(e, f[v].checked_sub(f[u])?);
        }
        Ok(out)
    }

    /// Coboundary `d1(omega)(u, v, w) = omega(u, v) + omega(v, w) - omega(u, w)`.
    pub fn coboundary_d1(
        &self,
        omega: &BTreeMap<DirectedEdge, ExactRat>,
    ) -> Result<BTreeMap<OrientedTriangle, ExactRat>, &'static str> {
        let mut out = BTreeMap::new();
        for &t @ OrientedTriangle(u, v, w) in &self.triangles {
            let e_uv = omega
                .get(&DirectedEdge(u, v))
                .copied()
                .ok_or("missing edge (u,v) in 1-cochain")?;
            let e_vw = omega
                .get(&DirectedEdge(v, w))
                .copied()
                .ok_or("missing edge (v,w) in 1-cochain")?;
            let e_uw = omega
                .get(&DirectedEdge(u, w))
                .copied()
                .ok_or("missing edge (u,w) in 1-cochain")?;
            let sum_uv_vw = e_uv.checked_add(e_vw)?;
            out.insert(t, sum_uv_vw.checked_sub(e_uw)?);
        }
        Ok(out)
    }

    /// Exact weighted L1 norm of a 1-cochain residual `r = omega - d0(f)`.
    pub fn weighted_l1_residual(
        &self,
        omega: &BTreeMap<DirectedEdge, ExactRat>,
        f: &[ExactRat],
        weights: &BTreeMap<DirectedEdge, ExactRat>,
    ) -> Result<ExactRat, &'static str> {
        let d0f = self.coboundary_d0(f)?;
        let mut total = ExactRat::zero();
        for &e in &self.edges {
            let w = weights.get(&e).copied().unwrap_or(ExactRat::one());
            if w < ExactRat::zero() {
                return Err("negative edge weight refused");
            }
            let om = omega.get(&e).copied().ok_or("missing edge in omega")?;
            let df = d0f.get(&e).copied().unwrap();
            let diff_abs = om.checked_sub(df)?.checked_abs()?;
            let weighted = w.checked_mul(diff_abs)?;
            total = total.checked_add(weighted)?;
        }
        Ok(total)
    }
}

/// Dual circulation witness verifying weak and strong L1 duality on a cycle.
#[derive(Clone, Debug)]
pub struct DualCirculationWitness {
    pub flow: BTreeMap<DirectedEdge, ExactRat>,
}

impl DualCirculationWitness {
    /// Checks divergence-free condition (`d0^T z = 0`) and capacity bound `|z_e| <= w_e`,
    /// returning the dual objective `<z, omega>`.
    pub fn certify_lower_bound(
        &self,
        complex: &FiniteComplex2D,
        omega: &BTreeMap<DirectedEdge, ExactRat>,
        weights: &BTreeMap<DirectedEdge, ExactRat>,
    ) -> Result<ExactRat, &'static str> {
        let mut div = vec![ExactRat::zero(); complex.num_vertices];
        let mut dual_obj = ExactRat::zero();
        for &e @ DirectedEdge(u, v) in &complex.edges {
            let z = self.flow.get(&e).copied().unwrap_or(ExactRat::zero());
            let w = weights.get(&e).copied().unwrap_or(ExactRat::one());
            let z_abs = z.checked_abs()?;
            if z_abs > w {
                return Err("dual flow exceeds edge capacity bound");
            }
            div[v] = div[v].checked_add(z)?;
            div[u] = div[u].checked_sub(z)?;
            let om = omega.get(&e).copied().ok_or("missing edge in omega")?;
            let term = z.checked_mul(om)?;
            dual_obj = dual_obj.checked_add(term)?;
        }
        for d in div {
            if d != ExactRat::zero() {
                return Err("dual witness is not divergence-free");
            }
        }
        Ok(dual_obj)
    }
}

/// Higher-cell / covering-edge projection operator `P_sigma` on 4-state parity distribution `(p00, p01, p10, p11)`.
/// Preserves single-site marginals while annihilating the 2-body parity correlation `(p00 + p11) - (p01 + p10)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourStateTable(pub [ExactRat; 4]);

impl FourStateTable {
    pub fn total_mass(&self) -> ExactRat {
        self.0[0].add(self.0[1]).add(self.0[2]).add(self.0[3])
    }

    pub fn marginal_x(&self) -> ExactRat {
        self.0[0].add(self.0[1]).sub(self.0[2].add(self.0[3]))
    }

    pub fn marginal_y(&self) -> ExactRat {
        self.0[0].add(self.0[2]).sub(self.0[1].add(self.0[3]))
    }

    pub fn parity_correlator(&self) -> ExactRat {
        self.0[0].add(self.0[3]).sub(self.0[1].add(self.0[2]))
    }

    pub fn checked_project_one_local(&self) -> Result<Self, &'static str> {
        let pos = self.0[0].checked_add(self.0[3])?;
        let neg = self.0[1].checked_add(self.0[2])?;
        let c = pos.checked_sub(neg)?;
        let quarter_c = c.checked_div(ExactRat::from_int(4))?;
        Ok(Self([
            self.0[0].checked_sub(quarter_c)?,
            self.0[1].checked_add(quarter_c)?,
            self.0[2].checked_add(quarter_c)?,
            self.0[3].checked_sub(quarter_c)?,
        ]))
    }

    /// Projects onto the 1-local tangent space by removing the 2-body parity component `c / 4 * (+1, -1, -1, +1)`.
    pub fn project_one_local(&self) -> Self {
        self.checked_project_one_local()
            .expect("FourStateTable::project_one_local overflow")
    }
}

/// Prime Triad Router over coprime moduli `(2, 3, 5)` (modulus 30).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrimeTriadResidue {
    pub r2: i128,
    pub r3: i128,
    pub r5: i128,
}

impl PrimeTriadResidue {
    pub fn encode(x: i128) -> Self {
        Self {
            r2: x.rem_euclid(2),
            r3: x.rem_euclid(3),
            r5: x.rem_euclid(5),
        }
    }

    /// Reconstructs the unique residue in `0..30` via Chinese Remainder Theorem weights `(15, 10, 6)`.
    pub fn decode_mod30(self) -> Result<i128, &'static str> {
        if !(0..2).contains(&self.r2) || !(0..3).contains(&self.r3) || !(0..5).contains(&self.r5) {
            return Err("invalid prime triad channel residue");
        }
        Ok((15 * self.r2 + 10 * self.r3 + 6 * self.r5).rem_euclid(30))
    }
}

/// Multi-ledger admission replay engine (`OWE-12` / `AdmissionReplay`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerEvent {
    InscribeMark(u64),
    RetainDifference(u64, u64),
    ComposeStep(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayReceipt {
    pub accepted: bool,
    pub distinct_marks: usize,
    pub retention_cost: u64,
    pub composition_cost: u64,
    pub total_cost: u64,
}

pub fn replay_admission_ledger(events: &[LedgerEvent], budget: u64) -> Result<ReplayReceipt, &'static str> {
    if events.is_empty() {
        return Err("empty ledger trace refused");
    }
    let mut marks = Vec::new();
    let mut retention_cost = 0u64;
    let mut composition_cost = 0u64;

    for ev in events {
        match *ev {
            LedgerEvent::InscribeMark(m) => {
                if !marks.contains(&m) {
                    marks.push(m);
                }
                retention_cost = retention_cost
                    .checked_add(1)
                    .ok_or("ledger cost overflow refused")?;
            }
            LedgerEvent::RetainDifference(a, b) => {
                if a == b {
                    return Err("reflexive non-difference refused");
                }
                if !marks.contains(&a) || !marks.contains(&b) {
                    return Err("unadmitted mark in difference witness refused");
                }
                retention_cost = retention_cost
                    .checked_add(2)
                    .ok_or("ledger cost overflow refused")?;
            }
            LedgerEvent::ComposeStep(w) => {
                if w == 0 {
                    return Err("zero-weight composition step refused");
                }
                composition_cost = composition_cost
                    .checked_add(w)
                    .ok_or("ledger cost overflow refused")?;
            }
        }
    }

    let total_cost = retention_cost
        .checked_add(composition_cost)
        .ok_or("ledger cost overflow refused")?;
    Ok(ReplayReceipt {
        accepted: total_cost <= budget,
        distinct_marks: marks.len(),
        retention_cost,
        composition_cost,
        total_cost,
    })
}

// Ported from code/python (2026-11-12).
pub mod wdp;
pub mod po;
#[path = "sciences/physics/quantum_physics/foundations/gauge_selection/mod.rs"]
pub mod gauge_selection;
pub use wdp::genesis_bridges as wdp_genesis_bridges;
#[path = "sciences/physics/quantum_physics/supplements/mod.rs"]
pub mod wdp_quantum_supplements;
pub use wdp::standalone_calculi as wdp_standalone_calculi;
pub mod comparison_propagation;

/// Finite information and succession kernels of the Codex spine.
#[path = "math/information_theory/mod.rs"]
pub mod information_theory;
pub use information_theory as spine;

pub mod presentation;

pub mod lggr_recovery;

pub mod reconstruction_certificate;
