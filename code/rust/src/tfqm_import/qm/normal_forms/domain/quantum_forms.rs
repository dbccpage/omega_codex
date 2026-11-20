//! Exact fermion-sign and quantile-sketch normal forms.
//!
//! Ports `normal_forms/domain/quantum_forms.py`: BSS-NF (binary sign gauge or
//! a frustrated cycle: one with an odd number of positive edges, of any
//! length), MIC-NF (meron involutive cancellation),
//! and the epsilon-BQNF quantile sketch cochain. The sketch works in `f64`
//! because the Python works in `float` on purpose there.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/domain/quantum_forms.rs
//! (port of simplex-normal-forms 17a9adf normal_forms/domain/quantum_forms.py).
//! AuthorityEffect: None.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use num_rational::BigRational;
use num_traits::{Signed, Zero};

use super::error::{DomainError, DomainResult};
use super::pyfmt;
use super::scalar::Scalar;

/// Verification result for the binary sign-switching normal form.
#[derive(Debug, Clone, PartialEq)]
pub struct BssnfResult {
    /// Terminal route name.
    pub terminal: String,
    /// A gauge exists.
    pub gaugeable: bool,
    /// The gauge in {0, 1}^N, when one exists.
    pub gauge: Option<Vec<u8>>,
    /// The frustrated odd cycle, when none exists (closed: first vertex repeated last).
    pub odd_cycle: Option<Vec<usize>>,
    /// The gauge-transformed matrix, when a gauge exists.
    pub transformed_matrix: Option<Vec<Vec<BigRational>>>,
}

fn parse_symmetric_matrix(matrix: &[Vec<Scalar>]) -> DomainResult<Vec<Vec<BigRational>>> {
    let n = matrix.len();
    if n == 0 {
        return Err(DomainError::value("Matrix cannot be empty"));
    }
    let mut out = Vec::with_capacity(n);
    for (i, row) in matrix.iter().enumerate() {
        if row.len() != n {
            return Err(DomainError::value(format!(
                "Matrix must be square: row {i} has length {} != {n}",
                row.len()
            )));
        }
        let mut parsed = Vec::with_capacity(n);
        for (j, val) in row.iter().enumerate() {
            if val.is_float() {
                return Err(DomainError::value(format!("FloatContaminationRefusal at H[{i}][{j}]: floats forbidden")));
            }
            parsed.push(val.to_rational()?);
        }
        out.push(parsed);
    }
    for i in 0..n {
        for j in i + 1..n {
            if out[i][j] != out[j][i] {
                return Err(DomainError::value(format!("NonSymmetricRefusal: H[{i}][{j}] != H[{j}][{i}]")));
            }
        }
    }
    Ok(out)
}

fn build_adjacency(m: &[Vec<BigRational>]) -> Vec<Vec<(usize, u8)>> {
    let n = m.len();
    let mut adj = vec![Vec::new(); n];
    for i in 0..n {
        for j in i + 1..n {
            let val = &m[i][j];
            if !val.is_zero() {
                let bit = if val.is_positive() { 1 } else { 0 };
                adj[i].push((j, bit));
                adj[j].push((i, bit));
            }
        }
    }
    adj
}

fn extract_odd_cycle(u: usize, v: usize, parent: &[Option<usize>]) -> Vec<usize> {
    let ancestors = |start: usize| {
        let mut path = vec![start];
        let mut cur = start;
        while let Some(p) = parent[cur] {
            cur = p;
            path.push(cur);
        }
        path
    };
    let path_u: HashSet<usize> = ancestors(u).into_iter().collect();
    let lca = ancestors(v).into_iter().find(|n| path_u.contains(n)).expect("both ends lie in one search tree");
    let mut cycle = Vec::new();
    let mut cur = u;
    while cur != lca {
        cycle.push(cur);
        cur = parent[cur].expect("walks toward the common ancestor");
    }
    cycle.push(lca);
    let mut v_branch = Vec::new();
    cur = v;
    while cur != lca {
        v_branch.push(cur);
        cur = parent[cur].expect("walks toward the common ancestor");
    }
    cycle.extend(v_branch.into_iter().rev());
    cycle.push(u);
    cycle
}

fn solve_gauge(adj: &[Vec<(usize, u8)>]) -> Result<Vec<u8>, Vec<usize>> {
    let n = adj.len();
    let mut gauge: Vec<Option<u8>> = vec![None; n];
    let mut parent: Vec<Option<usize>> = vec![None; n];
    for root in 0..n {
        if gauge[root].is_some() {
            continue;
        }
        gauge[root] = Some(0);
        let mut queue = VecDeque::from([root]);
        while let Some(source) = queue.pop_front() {
            for &(target, bit) in &adj[source] {
                let required = gauge[source].expect("visited") ^ bit;
                match gauge[target] {
                    None => {
                        gauge[target] = Some(required);
                        parent[target] = Some(source);
                        queue.push_back(target);
                    }
                    Some(g) if g != required => return Err(extract_odd_cycle(source, target, &parent)),
                    Some(_) => {}
                }
            }
        }
    }
    Ok(gauge.into_iter().map(|g| g.unwrap_or(0)).collect())
}

/// BSS-NF for a real symmetric matrix: refuse floats and asymmetry, then find a
/// {0, 1} gauge making every off-diagonal entry non-positive, or return a
/// frustrated cycle (odd count of positive edges; its length need not be odd).
pub fn verify_bssnf(matrix: &[Vec<Scalar>]) -> DomainResult<BssnfResult> {
    let m = parse_symmetric_matrix(matrix)?;
    let n = m.len();
    let adj = build_adjacency(&m);
    match solve_gauge(&adj) {
        Err(cycle) => Ok(BssnfResult {
            terminal: "OddCycleFrustratedObstruction".to_string(),
            gaugeable: false,
            gauge: None,
            odd_cycle: Some(cycle),
            transformed_matrix: None,
        }),
        Ok(gauge) => {
            let sign = |g: u8| if g == 1 { -1i64 } else { 1 };
            let transformed: Vec<Vec<BigRational>> = (0..n)
                .map(|i| (0..n).map(|j| &m[i][j] * pyfmt::int(sign(gauge[i]) * sign(gauge[j]))).collect())
                .collect();
            let terminal = if gauge.iter().any(|g| *g != 0) { "StoquasticExactRepair" } else { "RestrictedSignGaugeRepair" };
            Ok(BssnfResult {
                terminal: terminal.to_string(),
                gaugeable: true,
                gauge: Some(gauge),
                odd_cycle: None,
                transformed_matrix: Some(transformed),
            })
        }
    }
}

/// Verification result for the meron involutive cancellation normal form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MicnfResult {
    /// Terminal route name.
    pub terminal: String,
    /// Cancelling pairs, in first-seen order.
    pub pairs: Vec<(String, String)>,
    /// Surviving path names.
    pub survivors: Vec<String>,
    /// Signed weight sum over every sector.
    pub signed_sum: BigRational,
    /// Weight sum over the survivors.
    pub survivor_sum: BigRational,
}

/// One declared sector: `path_id`, `weight`, `sign`.
#[derive(Debug, Clone, PartialEq)]
pub struct MicnfSector {
    /// The path name.
    pub path_id: String,
    /// The weight (floats are refused).
    pub weight: Scalar,
    /// The sign, which must be +1 or -1.
    pub sign: i64,
}

fn refusal(terminal: &str) -> MicnfResult {
    MicnfResult {
        terminal: terminal.to_string(),
        pairs: Vec::new(),
        survivors: Vec::new(),
        signed_sum: BigRational::zero(),
        survivor_sum: BigRational::zero(),
    }
}

/// MIC-NF: involution law, fixed-point freedom, sign reversal, weight preservation, survivors with sign +1
/// (the survivor weights themselves are not checked to be nonnegative).
pub fn verify_micnf(
    sectors: &[MicnfSector],
    cancellation_ids: &[String],
    involution_map: &HashMap<String, String>,
) -> DomainResult<MicnfResult> {
    // Parse sectors, keeping first-insertion order and last-write values, as a dict does.
    let mut order: Vec<String> = Vec::new();
    let mut by_id: HashMap<String, (BigRational, i64)> = HashMap::new();
    for s in sectors {
        if s.weight.is_float() {
            return Err(DomainError::value(format!(
                "FloatContaminationRefusal: weight for {} must be rational",
                s.path_id
            )));
        }
        if s.sign != -1 && s.sign != 1 {
            return Err(DomainError::value(format!("Sign must be +1 or -1, got {}", s.sign)));
        }
        if !by_id.contains_key(&s.path_id) {
            order.push(s.path_id.clone());
        }
        by_id.insert(s.path_id.clone(), (s.weight.to_rational()?, s.sign));
    }
    let c_set: HashSet<&String> = cancellation_ids.iter().collect();
    let mut pairs = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    for x in cancellation_ids {
        if !by_id.contains_key(x) {
            return Err(DomainError::value(format!(
                "Cancellation path {} not in declared sectors",
                pyfmt::repr_str(x)
            )));
        }
        let partner = involution_map.get(x);
        let y = match partner {
            Some(p) if c_set.contains(p) => p.clone(),
            _ => {
                return Err(DomainError::value(format!(
                    "Involution map must map cancellation set into itself: {x} -> {}",
                    partner.map(String::as_str).unwrap_or("None")
                )))
            }
        };
        if *x == y {
            return Ok(refusal("FixedPointViolationRefusal"));
        }
        if involution_map.get(&y) != Some(x) {
            return Err(DomainError::value(format!(
                "Involution property violated: Xi(Xi({x})) = {} != {x}",
                involution_map.get(&y).map(String::as_str).unwrap_or("None")
            )));
        }
        let (w, sg) = &by_id[x];
        let (pw, psg) = by_id.get(&y).ok_or_else(|| DomainError::key(pyfmt::repr_str(&y)))?;
        if *sg != -*psg {
            return Ok(refusal("SignPreservingPairRefusal"));
        }
        if w != pw {
            return Ok(refusal("WeightMismatchRefusal"));
        }
        if !seen.contains(x) && !seen.contains(&y) {
            pairs.push((x.clone(), y.clone()));
            seen.insert(x.clone());
            seen.insert(y);
        }
    }
    let mut survivors = Vec::new();
    let mut survivor_sum = BigRational::zero();
    for name in &order {
        if c_set.contains(name) {
            continue;
        }
        let (w, sg) = &by_id[name];
        if *sg != 1 {
            return Ok(refusal("NegativeSurvivorRefusal"));
        }
        survivors.push(name.clone());
        survivor_sum += w;
    }
    let signed_sum = order.iter().fold(BigRational::zero(), |acc, name| {
        let (w, sg) = &by_id[name];
        acc + w * pyfmt::int(*sg)
    });
    if signed_sum != survivor_sum {
        return Err(DomainError::value(format!(
            "Arithmetic contradiction: signed_sum ({}) != survivor_sum ({})",
            pyfmt::fraction_str(&signed_sum),
            pyfmt::fraction_str(&survivor_sum)
        )));
    }
    Ok(MicnfResult { terminal: "MeronExactCancellation".to_string(), pairs, survivors, signed_sum, survivor_sum })
}

/// Verification result for the epsilon-BQNF quantile sketch repair.
#[derive(Debug, Clone, PartialEq)]
pub struct QuantileRepairResult {
    /// `Repair` or `Recompute`.
    pub terminal: String,
    /// The sketch estimate, when computed.
    pub estimated_quantile: Option<f64>,
    /// The exact linear-interpolation quantile, when values exist.
    pub true_quantile: Option<f64>,
    /// `|estimated - true|`, when both exist.
    pub error_delta: Option<f64>,
    /// The tolerance used.
    pub tolerance: f64,
    /// The error is within tolerance.
    pub within_tolerance: bool,
    /// Why this route was taken.
    pub reason: String,
}

/// A fixed-width bucket histogram that supports streaming insertion and deletion.
#[derive(Debug, Clone, PartialEq)]
pub struct QuantileSketchCochain {
    /// Bucket width.
    pub bucket_width: f64,
    /// Bucket index to count; empty buckets are removed.
    pub buckets: BTreeMap<i64, i64>,
    /// Total count.
    pub total_count: i64,
}

impl Default for QuantileSketchCochain {
    fn default() -> Self {
        Self::new(10.0)
    }
}

impl QuantileSketchCochain {
    /// An empty sketch with the given bucket width.
    pub fn new(bucket_width: f64) -> Self {
        Self { bucket_width, buckets: BTreeMap::new(), total_count: 0 }
    }

    fn bucket_of(&self, value: f64) -> DomainResult<i64> {
        let b = (value / self.bucket_width).floor();
        if b.is_nan() {
            return Err(DomainError::value("cannot convert float NaN to integer"));
        }
        if !b.is_finite() || b < i64::MIN as f64 || b >= i64::MAX as f64 {
            return Err(DomainError::value("cannot convert float infinity to integer"));
        }
        Ok(b as i64)
    }

    /// Insert one value.
    pub fn add(&mut self, value: f64) -> DomainResult<()> {
        let b = self.bucket_of(value)?;
        *self.buckets.entry(b).or_insert(0) += 1;
        self.total_count += 1;
        Ok(())
    }

    /// Delete one value, if its bucket is occupied.
    pub fn remove(&mut self, value: f64) -> DomainResult<()> {
        let b = self.bucket_of(value)?;
        if let Some(c) = self.buckets.get_mut(&b) {
            if *c > 0 {
                *c -= 1;
                if *c == 0 {
                    self.buckets.remove(&b);
                }
                self.total_count -= 1;
            }
        }
        Ok(())
    }

    /// Piecewise-linear quantile estimate inside the bucket that reaches rank `q * total`.
    pub fn estimate_quantile(&self, q: f64) -> Option<f64> {
        if self.total_count == 0 || self.buckets.is_empty() {
            return None;
        }
        let target = q * self.total_count as f64;
        let mut cum: i64 = 0;
        for (&b, &cnt) in &self.buckets {
            if (cum + cnt) as f64 >= target {
                let lower = b as f64 * self.bucket_width;
                let upper = (b + 1) as f64 * self.bucket_width;
                let frac = if cnt > 0 { (target - cum as f64) / cnt as f64 } else { 0.0 };
                return Some(lower + frac * (upper - lower));
            }
            cum += cnt;
        }
        let last = *self.buckets.keys().next_back().expect("nonempty");
        Some((last + 1) as f64 * self.bucket_width)
    }
}

fn linear_quantile(values: &[f64], q: f64) -> f64 {
    let mut sorted = values.to_vec();
    sorted.sort_by(f64::total_cmp);
    if sorted.len() == 1 {
        return sorted[0];
    }
    let position = q * (sorted.len() - 1) as f64;
    let low = position.floor() as usize;
    let high = position.ceil() as usize;
    let fraction = position - low as f64;
    if low == high {
        return sorted[low];
    }
    (1.0 - fraction) * sorted[low] + fraction * sorted[high]
}

fn recompute(true_quantile: Option<f64>, tolerance: f64, reason: &str) -> QuantileRepairResult {
    QuantileRepairResult {
        terminal: "Recompute".to_string(),
        estimated_quantile: None,
        true_quantile,
        error_delta: None,
        tolerance,
        within_tolerance: false,
        reason: reason.to_string(),
    }
}

/// Route a quantile sketch repair: missing or empty sketch recomputes; otherwise repair iff within tolerance.
pub fn verify_quantile_sketch_repair(
    sketch: Option<&QuantileSketchCochain>,
    true_values: &[f64],
    q: f64,
    tolerance: f64,
) -> DomainResult<QuantileRepairResult> {
    if true_values.is_empty() {
        return Ok(recompute(None, tolerance, "EmptyPartitionValues"));
    }
    if !(0.0..=1.0).contains(&q) {
        return Err(DomainError::value(format!(
            "Quantile parameter q must be in [0, 1], got {}",
            pyfmt::float_repr(q)
        )));
    }
    let true_q = linear_quantile(true_values, q);
    let Some(sketch) = sketch else {
        return Ok(recompute(Some(true_q), tolerance, "MissingQuantileSketch"));
    };
    if sketch.total_count == 0 {
        return Ok(recompute(Some(true_q), tolerance, "EmptyQuantileSketch"));
    }
    let Some(est) = sketch.estimate_quantile(q) else {
        return Ok(recompute(Some(true_q), tolerance, "UncomputableSketchQuantile"));
    };
    let err = (est - true_q).abs();
    let within = err <= tolerance;
    let reason = if within {
        format!("Quantile error {err:.4} within tolerance {}", pyfmt::float_repr(tolerance))
    } else {
        format!("Quantile error {err:.4} exceeds tolerance {}", pyfmt::float_repr(tolerance))
    };
    Ok(QuantileRepairResult {
        terminal: if within { "Repair" } else { "Recompute" }.to_string(),
        estimated_quantile: Some(est),
        true_quantile: Some(true_q),
        error_delta: Some(err),
        tolerance,
        within_tolerance: within,
        reason,
    })
}
