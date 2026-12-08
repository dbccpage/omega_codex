#![forbid(unsafe_code)]

//! Hermetic zero-float exact rational verifier for bounded `tfq_2520` (`OPS-LEAN-GAP`),
//! `tfq_2513` (`OPS-Z2-WITNESS-FALSE-NEGATIVES`), Vorob'ev acyclic gluing (`tfq_2515`),
//! cover descent (`tfq_2506`..`tfq_2508`), and Caru's `(2, 2, 4)` counterexample
//! (`arXiv:1701.00656v1`, `LIB-001079`).

use core::cmp::Ordering;
use core::fmt;

/// Exact reduced rational `num / den` with `den > 0`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct Rat {
    pub num: i128,
    pub den: i128,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PilotError {
    ZeroDenominator,
    Overflow,
    DimensionMismatch,
    EmptyWeights,
    ZeroTotalWeight,
    NegativeProbability,
    MassNotOne { ctx: BellCtx, sum: Rat },
    SignallingModel,
    NotAcyclic,
    SupportViolation { ctx: BellCtx, x: usize, y: usize, coeff: i128 },
    AnchorMismatch { ctx: BellCtx, x: usize, y: usize, got: i128, expected: i128 },
    OverlapMismatch { edge: OverlapEdge, outcome: usize, diff: i128 },
    DualCertificationFailed { uncovered_assignment: [usize; 4] },
}

impl fmt::Display for PilotError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rat {
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    pub const ONE: Rat = Rat { num: 1, den: 1 };

    pub fn new(num: i128, den: i128) -> Result<Self, PilotError> {
        if den == 0 {
            return Err(PilotError::ZeroDenominator);
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let sign: i128 = if (num < 0) ^ (den < 0) { -1 } else { 1 };
        let abs_n = num.unsigned_abs();
        let abs_d = den.unsigned_abs();
        let g = gcd_u128(abs_n, abs_d);
        let rn = i128::try_from(abs_n / g).map_err(|_| PilotError::Overflow)? * sign;
        let rd = i128::try_from(abs_d / g).map_err(|_| PilotError::Overflow)?;
        Ok(Self { num: rn, den: rd })
    }

    pub fn from_i128(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn add(self, rhs: Self) -> Result<Self, PilotError> {
        let a = self.num.checked_mul(rhs.den).ok_or(PilotError::Overflow)?;
        let b = rhs.num.checked_mul(self.den).ok_or(PilotError::Overflow)?;
        let num = a.checked_add(b).ok_or(PilotError::Overflow)?;
        let den = self.den.checked_mul(rhs.den).ok_or(PilotError::Overflow)?;
        Self::new(num, den)
    }

    pub fn sub(self, rhs: Self) -> Result<Self, PilotError> {
        let neg_num = rhs.num.checked_neg().ok_or(PilotError::Overflow)?;
        self.add(Self { num: neg_num, den: rhs.den })
    }

    pub fn mul(self, rhs: Self) -> Result<Self, PilotError> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs());
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs());
        let n1 = self.num / i128::try_from(g1).map_err(|_| PilotError::Overflow)?;
        let d2 = rhs.den / i128::try_from(g1).map_err(|_| PilotError::Overflow)?;
        let n2 = rhs.num / i128::try_from(g2).map_err(|_| PilotError::Overflow)?;
        let d1 = self.den / i128::try_from(g2).map_err(|_| PilotError::Overflow)?;
        let num = n1.checked_mul(n2).ok_or(PilotError::Overflow)?;
        let den = d1.checked_mul(d2).ok_or(PilotError::Overflow)?;
        Self::new(num, den)
    }

    pub fn div(self, rhs: Self) -> Result<Self, PilotError> {
        if rhs.num == 0 {
            return Err(PilotError::ZeroDenominator);
        }
        self.mul(Self::new(rhs.den, rhs.num)?)
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_positive(self) -> bool {
        self.num > 0
    }

    pub fn is_negative(self) -> bool {
        self.num < 0
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = self.num * other.den;
        let rhs = other.num * self.den;
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Rational normalization bridging natural-number weight lists (`LggrFiniteResults.Meas`)
/// to probability vectors summing to exact `1`.
pub fn normalize_nat_weights(weights: &[u64]) -> Result<Vec<Rat>, PilotError> {
    if weights.is_empty() {
        return Err(PilotError::EmptyWeights);
    }
    let total: u128 = weights.iter().map(|&w| w as u128).sum();
    if total == 0 {
        return Err(PilotError::ZeroTotalWeight);
    }
    let total_i128 = i128::try_from(total).map_err(|_| PilotError::Overflow)?;
    weights
        .iter()
        .map(|&w| Rat::new(w as i128, total_i128))
        .collect()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum BellCtx {
    A1B1 = 0,
    A1B2 = 1,
    A2B1 = 2,
    A2B2 = 3,
}

impl BellCtx {
    pub const ALL: [BellCtx; 4] = [BellCtx::A1B1, BellCtx::A1B2, BellCtx::A2B1, BellCtx::A2B2];

    pub fn idx(self) -> usize {
        self as usize
    }

    pub fn project(self, g: &[usize; 4]) -> (usize, usize) {
        match self {
            BellCtx::A1B1 => (g[0], g[2]),
            BellCtx::A1B2 => (g[0], g[3]),
            BellCtx::A2B1 => (g[1], g[2]),
            BellCtx::A2B2 => (g[1], g[3]),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum OverlapEdge {
    A1,
    A2,
    B1,
    B2,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DescentOutcome {
    Unique([usize; 4]),
    Multiple(usize),
    NoGlobalExtension,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DualLpCertificate {
    pub y_forbidden_mask: [Vec<Rat>; 4],
    pub objective_dot_e: Rat,
    pub min_column_dot: Rat,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BellEmpiricalModel {
    pub outcomes: usize,
    pub tables: [Vec<Rat>; 4],
}

impl BellEmpiricalModel {
    pub fn from_nat_weights(k: usize, raw: [&[u64]; 4]) -> Result<Self, PilotError> {
        if k == 0 {
            return Err(PilotError::DimensionMismatch);
        }
        let mut tables = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        for c in BellCtx::ALL {
            let row = raw[c.idx()];
            if row.len() != k * k {
                return Err(PilotError::DimensionMismatch);
            }
            tables[c.idx()] = normalize_nat_weights(row)?;
        }
        Self::from_rat_tables(k, tables)
    }

    pub fn from_rat_tables(k: usize, tables: [Vec<Rat>; 4]) -> Result<Self, PilotError> {
        if k == 0 {
            return Err(PilotError::DimensionMismatch);
        }
        for c in BellCtx::ALL {
            let row = &tables[c.idx()];
            if row.len() != k * k {
                return Err(PilotError::DimensionMismatch);
            }
            let mut sum = Rat::ZERO;
            for &v in row {
                if v.is_negative() {
                    return Err(PilotError::NegativeProbability);
                }
                sum = sum.add(v)?;
            }
            if sum != Rat::ONE {
                return Err(PilotError::MassNotOne { ctx: c, sum });
            }
        }
        Ok(Self { outcomes: k, tables })
    }

    pub fn get(&self, c: BellCtx, x: usize, y: usize) -> Rat {
        self.tables[c.idx()][x * self.outcomes + y]
    }

    pub fn marg_a(&self, c: BellCtx, x: usize) -> Result<Rat, PilotError> {
        let mut s = Rat::ZERO;
        for y in 0..self.outcomes {
            s = s.add(self.get(c, x, y))?;
        }
        Ok(s)
    }

    pub fn marg_b(&self, c: BellCtx, y: usize) -> Result<Rat, PilotError> {
        let mut s = Rat::ZERO;
        for x in 0..self.outcomes {
            s = s.add(self.get(c, x, y))?;
        }
        Ok(s)
    }

    pub fn delta0(&self) -> Result<Vec<(OverlapEdge, usize, Rat)>, PilotError> {
        let mut diffs = Vec::with_capacity(4 * self.outcomes);
        for v in 0..self.outcomes {
            diffs.push((OverlapEdge::A1, v, self.marg_a(BellCtx::A1B1, v)?.sub(self.marg_a(BellCtx::A1B2, v)?)?));
            diffs.push((OverlapEdge::A2, v, self.marg_a(BellCtx::A2B1, v)?.sub(self.marg_a(BellCtx::A2B2, v)?)?));
            diffs.push((OverlapEdge::B1, v, self.marg_b(BellCtx::A1B1, v)?.sub(self.marg_b(BellCtx::A2B1, v)?)?));
            diffs.push((OverlapEdge::B2, v, self.marg_b(BellCtx::A1B2, v)?.sub(self.marg_b(BellCtx::A2B2, v)?)?));
        }
        Ok(diffs)
    }

    pub fn is_no_signalling(&self) -> Result<bool, PilotError> {
        Ok(self.delta0()?.into_iter().all(|(_, _, d)| d.is_zero()))
    }

    pub fn global_support(&self) -> Vec<[usize; 4]> {
        let k = self.outcomes;
        let mut out = Vec::new();
        for a1 in 0..k {
            for a2 in 0..k {
                for b1 in 0..k {
                    for b2 in 0..k {
                        let g = [a1, a2, b1, b2];
                        if BellCtx::ALL.into_iter().all(|c| {
                            let (x, y) = c.project(&g);
                            self.get(c, x, y).is_positive()
                        }) {
                            out.push(g);
                        }
                    }
                }
            }
        }
        out
    }

    /// Canonical dual certificate supported on zero-probability cells (`y_{c,x,y} = 1` iff `e_c(x,y) = 0`):
    /// if `⟨y, e⟩ = 0` and `(A^T y)_g >= 1` for every `g`, weak LP duality certifies `NCF(e) = 0`.
    pub fn zero_cost_dual_lp_certificate(&self) -> Result<DualLpCertificate, PilotError> {
        let k = self.outcomes;
        let y_forbidden_mask: [Vec<Rat>; 4] = [0, 1, 2, 3].map(|ci| {
            self.tables[ci]
                .iter()
                .map(|&prob| if prob.is_zero() { Rat::ONE } else { Rat::ZERO })
                .collect()
        });
        let mut dot = Rat::ZERO;
        for c in BellCtx::ALL {
            for i in 0..(k * k) {
                dot = dot.add(y_forbidden_mask[c.idx()][i].mul(self.tables[c.idx()][i])?)?;
            }
        }
        let mut min_col: Option<Rat> = None;
        for a1 in 0..k {
            for a2 in 0..k {
                for b1 in 0..k {
                    for b2 in 0..k {
                        let g = [a1, a2, b1, b2];
                        let mut col_sum = Rat::ZERO;
                        for c in BellCtx::ALL {
                            let (x, y) = c.project(&g);
                            col_sum = col_sum.add(y_forbidden_mask[c.idx()][x * k + y])?;
                        }
                        if col_sum < Rat::ONE {
                            return Err(PilotError::DualCertificationFailed { uncovered_assignment: g });
                        }
                        min_col = Some(match min_col {
                            None => col_sum,
                            Some(cur) => if col_sum < cur { col_sum } else { cur },
                        });
                    }
                }
            }
        }
        Ok(DualLpCertificate {
            y_forbidden_mask,
            objective_dot_e: dot,
            min_column_dot: min_col.unwrap_or(Rat::ZERO),
        })
    }

    /// Matching families over the maximal cover glue uniquely (`tfq_2506`).
    pub fn classify_maximal_cover(&self) -> Vec<DescentOutcome> {
        let k = self.outcomes;
        let mut outcomes = Vec::new();
        for a1 in 0..k {
            for b1 in 0..k {
                if !self.get(BellCtx::A1B1, a1, b1).is_positive() {
                    continue;
                }
                for b2 in 0..k {
                    if !self.get(BellCtx::A1B2, a1, b2).is_positive() {
                        continue;
                    }
                    for a2 in 0..k {
                        if !self.get(BellCtx::A2B1, a2, b1).is_positive() {
                            continue;
                        }
                        if self.get(BellCtx::A2B2, a2, b2).is_positive() {
                            outcomes.push(DescentOutcome::Unique([a1, a2, b1, b2]));
                        }
                    }
                }
            }
        }
        outcomes
    }

    /// Matching families over the arc cover `{{a1, a2, b1}, {a2, b1, b2}}` omitting `{a1, b2}` (`tfq_2507`).
    pub fn classify_bell_arc_cover(&self) -> Vec<([usize; 3], [usize; 3], DescentOutcome)> {
        let k = self.outcomes;
        let mut results = Vec::new();
        for a1 in 0..k {
            for a2 in 0..k {
                for b1 in 0..k {
                    if !(self.get(BellCtx::A1B1, a1, b1).is_positive()
                        && self.get(BellCtx::A2B1, a2, b1).is_positive())
                    {
                        continue;
                    }
                    for b2 in 0..k {
                        if !self.get(BellCtx::A2B2, a2, b2).is_positive() {
                            continue;
                        }
                        let left = [a1, a2, b1];
                        let right = [a2, b1, b2];
                        let outcome = if self.get(BellCtx::A1B2, a1, b2).is_positive() {
                            DescentOutcome::Unique([a1, a2, b1, b2])
                        } else {
                            DescentOutcome::NoGlobalExtension
                        };
                        results.push((left, right, outcome));
                    }
                }
            }
        }
        results
    }

    pub fn check_fz_family(
        &self,
        target_ctx: BellCtx,
        target_pair: (usize, usize),
        family: &SignedSectionFamily,
    ) -> Result<(), PilotError> {
        let k = self.outcomes;
        for c in BellCtx::ALL {
            if family.tables[c.idx()].len() != k * k {
                return Err(PilotError::DimensionMismatch);
            }
            for x in 0..k {
                for y in 0..k {
                    let coeff = family.get(k, c, x, y);
                    if coeff != 0 && self.get(c, x, y).is_zero() {
                        return Err(PilotError::SupportViolation { ctx: c, x, y, coeff });
                    }
                }
            }
        }
        for x in 0..k {
            for y in 0..k {
                let got = family.get(k, target_ctx, x, y);
                let expected = if (x, y) == target_pair { 1 } else { 0 };
                if got != expected {
                    return Err(PilotError::AnchorMismatch { ctx: target_ctx, x, y, got, expected });
                }
            }
        }
        for (edge, outcome, diff) in family.delta0(k) {
            if diff != 0 {
                return Err(PilotError::OverlapMismatch { edge, outcome, diff });
            }
        }
        Ok(())
    }

    pub fn check_fz2_family(
        &self,
        target_ctx: BellCtx,
        target_pair: (usize, usize),
        family: &SignedSectionFamily,
    ) -> Result<(), PilotError> {
        let k = self.outcomes;
        for c in BellCtx::ALL {
            if family.tables[c.idx()].len() != k * k {
                return Err(PilotError::DimensionMismatch);
            }
            for x in 0..k {
                for y in 0..k {
                    let coeff = family.get(k, c, x, y);
                    if coeff != 0 && self.get(c, x, y).is_zero() {
                        return Err(PilotError::SupportViolation { ctx: c, x, y, coeff });
                    }
                }
            }
        }
        for x in 0..k {
            for y in 0..k {
                let got = family.get(k, target_ctx, x, y).rem_euclid(2);
                let expected = if (x, y) == target_pair { 1 } else { 0 };
                if got != expected {
                    return Err(PilotError::AnchorMismatch { ctx: target_ctx, x, y, got, expected });
                }
            }
        }
        for (edge, outcome, diff) in family.delta0(k) {
            let d_mod2 = diff.rem_euclid(2);
            if d_mod2 != 0 {
                return Err(PilotError::OverlapMismatch { edge, outcome, diff: d_mod2 });
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SignedSectionFamily {
    pub tables: [Vec<i128>; 4],
}

impl SignedSectionFamily {
    pub fn get(&self, k: usize, c: BellCtx, x: usize, y: usize) -> i128 {
        self.tables[c.idx()][x * k + y]
    }

    pub fn marg_a(&self, k: usize, c: BellCtx, x: usize) -> i128 {
        (0..k).map(|y| self.get(k, c, x, y)).sum()
    }

    pub fn marg_b(&self, k: usize, c: BellCtx, y: usize) -> i128 {
        (0..k).map(|x| self.get(k, c, x, y)).sum()
    }

    pub fn delta0(&self, k: usize) -> Vec<(OverlapEdge, usize, i128)> {
        let mut out = Vec::with_capacity(4 * k);
        for v in 0..k {
            out.push((OverlapEdge::A1, v, self.marg_a(k, BellCtx::A1B1, v) - self.marg_a(k, BellCtx::A1B2, v)));
            out.push((OverlapEdge::A2, v, self.marg_a(k, BellCtx::A2B1, v) - self.marg_a(k, BellCtx::A2B2, v)));
            out.push((OverlapEdge::B1, v, self.marg_b(k, BellCtx::A1B1, v) - self.marg_b(k, BellCtx::A2B1, v)));
            out.push((OverlapEdge::B2, v, self.marg_b(k, BellCtx::A1B2, v) - self.marg_b(k, BellCtx::A2B2, v)));
        }
        out
    }
}

/// Exact GYO reduction for finite hypergraphs (`tfq_2514` / `tfq_2515`).
pub fn is_gyo_acyclic(vertices: usize, hyperedges: &[Vec<usize>]) -> bool {
    let mut edges: Vec<Vec<usize>> = hyperedges
        .iter()
        .map(|e| {
            let mut v = e.clone();
            v.sort_unstable();
            v.dedup();
            v
        })
        .filter(|e| !e.is_empty())
        .collect();

    loop {
        let before = edges.len();
        edges.retain(|e| !e.is_empty());

        // Remove subsumed edges
        let mut keep = vec![true; edges.len()];
        for i in 0..edges.len() {
            for j in 0..edges.len() {
                if i == j || !keep[j] {
                    continue;
                }
                if edges[i].len() <= edges[j].len()
                    && edges[i].iter().all(|v| edges[j].contains(v))
                    && (edges[i].len() < edges[j].len() || i > j)
                {
                    keep[i] = false;
                    break;
                }
            }
        }
        let mut filtered = Vec::new();
        for (idx, e) in edges.into_iter().enumerate() {
            if keep[idx] {
                filtered.push(e);
            }
        }
        edges = filtered;

        // Remove vertices appearing in at most one edge (ears)
        let mut counts = vec![0usize; vertices];
        for e in &edges {
            for &v in e {
                if v < vertices {
                    counts[v] += 1;
                }
            }
        }
        let mut removed_vertex = false;
        for e in &mut edges {
            let old_len = e.len();
            e.retain(|&v| v < vertices && counts[v] > 1);
            if e.len() != old_len {
                removed_vertex = true;
            }
        }
        edges.retain(|e| !e.is_empty());

        if edges.is_empty() {
            return true;
        }
        if !removed_vertex && edges.len() == before {
            return false;
        }
    }
}

/// Vorob'ev join-tree product formula on `{0,1}, {1,2}, {2,3}` with binary outcomes (`tfq_2515`).
pub fn vorobev_path3_glue(
    e01: &[Rat; 4],
    e12: &[Rat; 4],
    e23: &[Rat; 4],
) -> Result<[Rat; 16], PilotError> {
    let mut m1_left = [Rat::ZERO; 2];
    let mut m1_right = [Rat::ZERO; 2];
    let mut m2_left = [Rat::ZERO; 2];
    let mut m2_right = [Rat::ZERO; 2];
    for x in 0..2 {
        for y in 0..2 {
            m1_left[y] = m1_left[y].add(e01[x * 2 + y])?;
            m1_right[x] = m1_right[x].add(e12[x * 2 + y])?;
            m2_left[y] = m2_left[y].add(e12[x * 2 + y])?;
            m2_right[x] = m2_right[x].add(e23[x * 2 + y])?;
        }
    }
    if m1_left != m1_right || m2_left != m2_right {
        return Err(PilotError::SignallingModel);
    }
    let mut dist = [Rat::ZERO; 16];
    for x0 in 0..2 {
        for x1 in 0..2 {
            for x2 in 0..2 {
                for x3 in 0..2 {
                    let denom = m1_left[x1].mul(m2_left[x2])?;
                    let val = if denom.is_zero() {
                        Rat::ZERO
                    } else {
                        e01[x0 * 2 + x1]
                            .mul(e12[x1 * 2 + x2])?
                            .mul(e23[x2 * 2 + x3])?
                            .div(denom)?
                    };
                    dist[(x0 << 3) | (x1 << 2) | (x2 << 1) | x3] = val;
                }
            }
        }
    }
    Ok(dist)
}

pub fn bell_nc2() -> BellEmpiricalModel {
    BellEmpiricalModel::from_nat_weights(2, [&[1, 0, 1, 0], &[1, 0, 0, 1], &[2, 0, 0, 0], &[1, 1, 0, 0]]).unwrap()
}

pub fn pr_box2() -> BellEmpiricalModel {
    BellEmpiricalModel::from_nat_weights(2, [&[1, 0, 0, 1], &[1, 0, 0, 1], &[1, 0, 0, 1], &[0, 1, 1, 0]]).unwrap()
}

pub fn caru10_model() -> BellEmpiricalModel {
    let mut t0 = vec![0u64; 16];
    for i in 0..4 {
        t0[i * 4 + i] = [3, 2, 2, 3][i];
    }
    let mut t1 = vec![0u64; 16];
    for ((x, y), w) in [((0, 0), 3), ((1, 0), 1), ((1, 1), 1), ((2, 1), 1), ((2, 2), 1), ((3, 2), 1), ((3, 3), 2)] {
        t1[x * 4 + y] = w;
    }
    let mut t2 = vec![0u64; 16];
    for ((x, y), w) in [((0, 0), 2), ((1, 0), 1), ((1, 1), 1), ((2, 1), 1), ((2, 2), 1), ((3, 2), 1), ((3, 3), 3)] {
        t2[x * 4 + y] = w;
    }
    let mut t3 = vec![0u64; 16];
    for ((x, y), w) in [((0, 1), 2), ((1, 2), 2), ((2, 3), 2), ((3, 0), 4)] {
        t3[x * 4 + y] = w;
    }
    BellEmpiricalModel::from_nat_weights(4, [&t0, &t1, &t2, &t3]).unwrap()
}

pub fn caru_allowed_cells() -> Vec<(BellCtx, usize, usize)> {
    let model = caru10_model();
    let mut cells = Vec::new();
    for c in BellCtx::ALL {
        for x in 0..4 {
            for y in 0..4 {
                if model.get(c, x, y).is_positive() {
                    cells.push((c, x, y));
                }
            }
        }
    }
    cells
}

fn blank_family(k: usize) -> [Vec<i128>; 4] {
    [vec![0; k * k], vec![0; k * k], vec![0; k * k], vec![0; k * k]]
}

fn family_from_sparse(pairs: [(BellCtx, &[(usize, usize, i128)]); 4]) -> SignedSectionFamily {
    let mut tables = blank_family(4);
    for (c, entries) in pairs {
        for &(x, y, w) in entries {
            tables[c.idx()][x * 4 + y] = w;
        }
    }
    SignedSectionFamily { tables }
}

/// Literal transcription of Section 4 in `LIB-001079` placing `[11]-[10]+[00]` at `(a1, b1)`.
pub fn caru_literal_sec4_buggy_witness() -> SignedSectionFamily {
    family_from_sparse([
        (BellCtx::A1B1, &[(1, 1, 1), (1, 0, -1), (0, 0, 1)]),
        (BellCtx::A1B2, &[]),
        (BellCtx::A2B1, &[(0, 0, 1)]),
        (BellCtx::A2B2, &[(0, 1, 1)]),
    ])
}

pub fn caru_witness_for(c0: BellCtx, x0: usize, y0: usize) -> Option<SignedSectionFamily> {
    let z_up1 = &[(0, 0, 1), (1, 0, -1), (1, 1, 1)];
    let z_up2 = &[(1, 1, 1), (2, 1, -1), (2, 2, 1)];
    let z_up3 = &[(2, 2, 1), (3, 2, -1), (3, 3, 1)];
    let z_down01 = &[(1, 0, 1), (1, 1, -1), (2, 1, 1), (2, 2, -1), (3, 2, 1)];
    let z_down12 = &[(2, 1, 1), (2, 2, -1), (3, 2, 1)];
    let z_up12 = &[(0, 0, 1), (1, 0, -1), (1, 1, 1), (2, 1, -1), (2, 2, 1)];
    let z_up23 = &[(1, 1, 1), (2, 1, -1), (2, 2, 1), (3, 2, -1), (3, 3, 1)];
    let z_up01 = &[(1, 0, 1), (1, 1, -1), (2, 1, 1)];

    match (c0, x0, y0) {
        (BellCtx::A1B1, 0, 0) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(0, 0, 1)]), (BellCtx::A1B2, z_up1), (BellCtx::A2B1, &[(0, 0, 1)]), (BellCtx::A2B2, &[(0, 1, 1)]),
        ])),
        (BellCtx::A1B1, 1, 1) | (BellCtx::A1B2, 1, 1) | (BellCtx::A2B2, 0, 1) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(1, 1, 1)]), (BellCtx::A1B2, &[(1, 1, 1)]), (BellCtx::A2B1, z_up1), (BellCtx::A2B2, &[(0, 1, 1)]),
        ])),
        (BellCtx::A1B1, 2, 2) | (BellCtx::A1B2, 2, 2) | (BellCtx::A2B2, 1, 2) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(2, 2, 1)]), (BellCtx::A1B2, &[(2, 2, 1)]), (BellCtx::A2B1, z_up2), (BellCtx::A2B2, &[(1, 2, 1)]),
        ])),
        (BellCtx::A1B1, 3, 3) | (BellCtx::A1B2, 3, 3) | (BellCtx::A2B2, 2, 3) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(3, 3, 1)]), (BellCtx::A1B2, &[(3, 3, 1)]), (BellCtx::A2B1, z_up3), (BellCtx::A2B2, &[(2, 3, 1)]),
        ])),
        (BellCtx::A1B2, 0, 0) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(0, 0, 1)]), (BellCtx::A1B2, &[(0, 0, 1)]), (BellCtx::A2B1, z_down01), (BellCtx::A2B2, &[(3, 0, 1)]),
        ])),
        (BellCtx::A1B2, 1, 0) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(1, 1, 1)]), (BellCtx::A1B2, &[(1, 0, 1)]), (BellCtx::A2B1, z_down12), (BellCtx::A2B2, &[(3, 0, 1)]),
        ])),
        (BellCtx::A1B2, 2, 1) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(2, 2, 1)]), (BellCtx::A1B2, &[(2, 1, 1)]), (BellCtx::A2B1, z_up12), (BellCtx::A2B2, &[(0, 1, 1)]),
        ])),
        (BellCtx::A1B2, 3, 2) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(3, 3, 1)]), (BellCtx::A1B2, &[(3, 2, 1)]), (BellCtx::A2B1, z_up23), (BellCtx::A2B2, &[(1, 2, 1)]),
        ])),
        (BellCtx::A2B1, 0, 0) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(0, 0, 1)]), (BellCtx::A1B2, z_up1), (BellCtx::A2B1, &[(0, 0, 1)]), (BellCtx::A2B2, &[(0, 1, 1)]),
        ])),
        (BellCtx::A2B1, 1, 0) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(0, 0, 1)]), (BellCtx::A1B2, z_up12), (BellCtx::A2B1, &[(1, 0, 1)]), (BellCtx::A2B2, &[(1, 2, 1)]),
        ])),
        (BellCtx::A2B1, 1, 1) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(1, 1, 1)]), (BellCtx::A1B2, z_up2), (BellCtx::A2B1, &[(1, 1, 1)]), (BellCtx::A2B2, &[(1, 2, 1)]),
        ])),
        (BellCtx::A2B1, 2, 1) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(1, 1, 1)]), (BellCtx::A1B2, z_up23), (BellCtx::A2B1, &[(2, 1, 1)]), (BellCtx::A2B2, &[(2, 3, 1)]),
        ])),
        (BellCtx::A2B1, 2, 2) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(2, 2, 1)]), (BellCtx::A1B2, z_up3), (BellCtx::A2B1, &[(2, 2, 1)]), (BellCtx::A2B2, &[(2, 3, 1)]),
        ])),
        (BellCtx::A2B1, 3, 2) | (BellCtx::A2B2, 3, 0) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(2, 2, 1)]), (BellCtx::A1B2, z_up01), (BellCtx::A2B1, &[(3, 2, 1)]), (BellCtx::A2B2, &[(3, 0, 1)]),
        ])),
        (BellCtx::A2B1, 3, 3) => Some(family_from_sparse([
            (BellCtx::A1B1, &[(3, 3, 1)]), (BellCtx::A1B2, z_down01), (BellCtx::A2B1, &[(3, 3, 1)]), (BellCtx::A2B2, &[(3, 0, 1)]),
        ])),
        _ => None,
    }
}
