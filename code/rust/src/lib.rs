//! Hermetic zero-float Rust kernels for the Witnessed Difference Programme (WDP)
//! and Projection Obstruction (PO) calculus.
//!
//! All arithmetic is exact over `i128` and reduced rational pairs `ExactRat`.

use std::collections::BTreeMap;
use std::fmt;

pub const fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    if a < 0 {
        a = -a;
    }
    if b < 0 {
        b = -b;
    }
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

/// Exact reduced rational number `num / den` with `den > 0`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExactRat {
    pub num: i128,
    pub den: i128,
}

impl ExactRat {
    pub fn new(num: i128, den: i128) -> Result<Self, &'static str> {
        if den == 0 {
            return Err("zero denominator refused");
        }
        let sign = if den < 0 { -1 } else { 1 };
        let n = num * sign;
        let d = den * sign;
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

    pub fn abs(self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den,
        }
    }

    pub fn add(self, other: Self) -> Self {
        Self::new(
            self.num * other.den + other.num * self.den,
            self.den * other.den,
        )
        .expect("positive product denominator")
    }

    pub fn sub(self, other: Self) -> Self {
        Self::new(
            self.num * other.den - other.num * self.den,
            self.den * other.den,
        )
        .expect("positive product denominator")
    }

    pub fn mul(self, other: Self) -> Self {
        Self::new(self.num * other.num, self.den * other.den)
            .expect("positive product denominator")
    }

    pub fn div(self, other: Self) -> Result<Self, &'static str> {
        if other.num == 0 {
            return Err("division by zero rational refused");
        }
        Self::new(self.num * other.den, self.den * other.num)
    }
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.num * other.den).cmp(&(other.num * self.den))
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

///Oriented triangle `(u, v, w)` with boundary `(u,v) + (v,w) - (u,w)`.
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
            out.insert(e, f[v].sub(f[u]));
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
            out.insert(t, e_uv.add(e_vw).sub(e_uw));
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
            total = total.add(w.mul(om.sub(df).abs()));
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
            if z.abs() > w {
                return Err("dual flow exceeds edge capacity bound");
            }
            div[v] = div[v].add(z);
            div[u] = div[u].sub(z);
            let om = omega.get(&e).copied().ok_or("missing edge in omega")?;
            dual_obj = dual_obj.add(z.mul(om));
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

    /// Projects onto the 1-local tangent space by removing the 2-body parity component `c / 4 * (+1, -1, -1, +1)`.
    pub fn project_one_local(&self) -> Self {
        let c = self.parity_correlator();
        let quarter_c = c.div(ExactRat::from_int(4)).unwrap();
        Self([
            self.0[0].sub(quarter_c),
            self.0[1].add(quarter_c),
            self.0[2].add(quarter_c),
            self.0[3].sub(quarter_c),
        ])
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
                retention_cost += 1;
            }
            LedgerEvent::RetainDifference(a, b) => {
                if a == b {
                    return Err("reflexive non-difference refused");
                }
                if !marks.contains(&a) || !marks.contains(&b) {
                    return Err("unadmitted mark in difference witness refused");
                }
                retention_cost += 2;
            }
            LedgerEvent::ComposeStep(w) => {
                if w == 0 {
                    return Err("zero-weight composition step refused");
                }
                composition_cost += w;
            }
        }
    }

    let total_cost = retention_cost + composition_cost;
    Ok(ReplayReceipt {
        accepted: total_cost <= budget,
        distinct_marks: marks.len(),
        retention_cost,
        composition_cost,
        total_cost,
    })
}
