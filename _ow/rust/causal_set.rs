// --- begin source: omega_engine_v0/src__engines__causal_set.rs bytes=42461 sha256=7de27f3fc3cd813e4eb2df6ec0d15076039118d14e3fc6d7894344ea82eaae90
//! --- yaml
//! title: causal_set
//! file_name: causal_set.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/causal_set.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! CAUSAL SET THEORY AS SHEAF EXTENSION (Lambda-060)
//!
//! Rust port of `anomalon_kernel/domain/invariants/catkit/causal_set.py`.
//!
//! Problem 000000001: Treat a causal set as a Category where objects are
//! events and morphisms are causal links. Define a Sheaf over this causal
//! category that assigns geometric data to each interval. Determine the
//! conditions under which this sheaf extends to a smooth manifold.
//!
//! Architecture:
//!     CausalSet  →  CausalCategory (thin category)
//!                         ↓
//!                    GeometricSheaf (presheaf + sheaf condition)
//!                         ↓
//!               ManifoldLikenessVerdict (Kan sandwich + descent)
//!
//! References:
//!   - Bombelli, Lee, Meyer, Sorkin, "Spacetime as a Causal Set" (1987)
//!   - Myrheim, "Statistical Geometry" (1978)
//!   - Meyer, "The Dimension of Causal Sets" (1988)
//!   - Benincasa, Dowker, "The Action for Causal Sets" (2010)

use pyo3::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

// =============================================================================
// CAUSAL EVENT
// =============================================================================

/// A spacetime event in a causal set.
///
/// In d-dimensional Minkowski space, coordinates are (t, x1, ..., x_{d-1}).
#[pyclass]
#[derive(Clone, Debug)]
pub struct CausalEvent {
    #[pyo3(get)]
    pub label: usize,
    #[pyo3(get)]
    pub coords: Vec<f64>, // (t, x1, x2, ...) — empty for abstract posets
}

impl PartialEq for CausalEvent {
    fn eq(&self, other: &Self) -> bool {
        self.label == other.label
    }
}
impl Eq for CausalEvent {}

impl std::hash::Hash for CausalEvent {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.label.hash(state);
    }
}

impl std::fmt::Display for CausalEvent {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.coords.is_empty() {
            write!(f, "e{}", self.label)
        } else {
            let c: Vec<String> = self.coords.iter().map(|x| format!("{:.3}", x)).collect();
            write!(f, "e{}({})", self.label, c.join(", "))
        }
    }
}

#[pymethods]
impl CausalEvent {
    #[new]
    fn new(label: usize, coords: Vec<f64>) -> Self {
        CausalEvent { label, coords }
    }

    fn __repr__(&self) -> String {
        format!("{}", self)
    }

    fn __eq__(&self, other: &CausalEvent) -> bool {
        self.label == other.label
    }

    fn __hash__(&self) -> u64 {
        self.label as u64
    }
}

// =============================================================================
// CAUSAL SET (LOCALLY FINITE POSET)
// =============================================================================

/// A locally finite partially ordered set (causal set).
///
/// Stores events and the causal order relation explicitly.
/// relation[i] contains the set of labels that event i precedes.
#[pyclass]
#[derive(Clone, Debug)]
pub struct CausalSet {
    #[pyo3(get)]
    pub events: Vec<CausalEvent>,
    /// label -> set of labels it precedes (not including self)
    pub relation: HashMap<usize, BTreeSet<usize>>,
}

impl CausalSet {
    /// Check if a ≼ b (a causally precedes b, or a == b).
    pub fn precedes(&self, a: usize, b: usize) -> bool {
        if a == b {
            return true;
        }
        self.relation
            .get(&a)
            .map_or(false, |succs| succs.contains(&b))
    }

    /// Compute the Alexandrov interval I(a,b) = {z : a ≼ z ≼ b}.
    /// Returns labels of events in the interval.
    pub fn interval(&self, a: usize, b: usize) -> Vec<usize> {
        if !self.precedes(a, b) {
            return Vec::new();
        }
        self.events
            .iter()
            .filter(|e| self.precedes(a, e.label) && self.precedes(e.label, b))
            .map(|e| e.label)
            .collect()
    }

    /// Count the number of causal relations among a set of labels.
    pub fn relations_in_interval(&self, labels: &[usize]) -> usize {
        let label_set: HashSet<usize> = labels.iter().copied().collect();
        let mut count = 0;
        for &lbl in labels {
            if let Some(succs) = self.relation.get(&lbl) {
                for &s in succs {
                    if s != lbl && label_set.contains(&s) {
                        count += 1;
                    }
                }
            }
        }
        count
    }

    /// Compute the longest chain length from a to b (number of links).
    /// Uses BFS-layered dynamic programming on the DAG.
    pub fn longest_chain(&self, a: usize, b: usize) -> usize {
        if !self.precedes(a, b) {
            return 0;
        }
        let elements = self.interval(a, b);
        if elements.len() <= 1 {
            return 0;
        }

        let label_set: HashSet<usize> = elements.iter().copied().collect();
        let mut dp: HashMap<usize, usize> = HashMap::new();
        dp.insert(a, 0);

        // BFS layers from a
        let mut visited: HashSet<usize> = HashSet::new();
        visited.insert(a);
        let mut current: Vec<usize> = vec![a];

        while !current.is_empty() {
            let mut next_layer: Vec<usize> = Vec::new();
            for &lbl in &current {
                if let Some(succs) = self.relation.get(&lbl) {
                    for &s in succs {
                        if label_set.contains(&s) && !visited.contains(&s) {
                            visited.insert(s);
                            next_layer.push(s);
                        }
                    }
                }
            }
            // DP update on current layer
            for &lbl in &current {
                if let Some(succs) = self.relation.get(&lbl) {
                    for &s in succs {
                        if label_set.contains(&s) {
                            let new_dist = dp.get(&lbl).copied().unwrap_or(0) + 1;
                            let entry = dp.entry(s).or_insert(0);
                            if new_dist > *entry {
                                *entry = new_dist;
                            }
                        }
                    }
                }
            }
            current = next_layer;
        }

        dp.get(&b).copied().unwrap_or(0)
    }

    /// Return the number of events.
    pub fn size(&self) -> usize {
        self.events.len()
    }
}

#[pymethods]
impl CausalSet {
    #[new]
    fn new(events: Vec<CausalEvent>, relation: HashMap<usize, BTreeSet<usize>>) -> Self {
        CausalSet { events, relation }
    }

    #[getter]
    fn size_py(&self) -> usize {
        self.size()
    }

    fn precedes_py(&self, a: usize, b: usize) -> bool {
        self.precedes(a, b)
    }

    fn interval_py(&self, a: usize, b: usize) -> Vec<usize> {
        self.interval(a, b)
    }

    fn longest_chain_py(&self, a: usize, b: usize) -> usize {
        self.longest_chain(a, b)
    }

    fn relations_in_interval_py(&self, labels: Vec<usize>) -> usize {
        self.relations_in_interval(&labels)
    }

    fn __repr__(&self) -> String {
        format!("CausalSet(n={}, relations={})",
            self.events.len(),
            self.relation.values().map(|s| s.len()).sum::<usize>()
        )
    }
}

// =============================================================================
// GEOMETRIC DATA
// =============================================================================

/// Geometric data assigned to a causal interval by the sheaf.
/// This is the 'stalk' of the geometric sheaf at an interval I(x,y).
#[pyclass]
#[derive(Clone, Debug)]
pub struct GeometricData {
    #[pyo3(get)]
    pub volume: usize,
    #[pyo3(get)]
    pub dimension: f64,
    #[pyo3(get)]
    pub curvature: f64,
    #[pyo3(get)]
    pub chain_length: usize,
}

#[pymethods]
impl GeometricData {
    #[new]
    fn new(volume: usize, dimension: f64, curvature: f64, chain_length: usize) -> Self {
        GeometricData { volume, dimension, curvature, chain_length }
    }

    fn __repr__(&self) -> String {
        format!(
            "GeometricData(vol={}, dim={:.2}, curv={:.2}, chain={})",
            self.volume, self.dimension, self.curvature, self.chain_length
        )
    }

    fn __eq__(&self, other: &GeometricData) -> bool {
        self.volume == other.volume
            && (self.dimension - other.dimension).abs() < 0.3
            && (self.curvature - other.curvature).abs() < 0.3
            && self.chain_length == other.chain_length
    }
}

// =============================================================================
// MYRHEIM-MEYER DIMENSION ESTIMATOR
// =============================================================================

/// Invert the Myrheim-Meyer relation to get dimension from ordering fraction.
///
/// For d-dimensional Minkowski space:
///     f_d = Gamma(d+1) * Gamma(d/2) / (4 * Gamma(3d/2))
///
/// We numerically invert via binary search for d in [1, 10].
fn mm_fraction_to_dimension(f: f64) -> f64 {
    if f <= 0.0 {
        return 0.0;
    }
    if f >= 1.0 {
        return 1.0;
    }

    fn mm_fraction(d: f64) -> f64 {
        // Gamma via Lanczos approximation (or use ln_gamma from std)
        let num = gamma(d + 1.0) * gamma(d / 2.0);
        let den = 4.0 * gamma(3.0 * d / 2.0);
        if den.abs() < 1e-30 {
            return 0.0;
        }
        num / den
    }

    let mut lo = 1.0_f64;
    let mut hi = 10.0_f64;
    for _ in 0..64 {
        let mid = (lo + hi) / 2.0;
        if mm_fraction(mid) > f {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    (lo + hi) / 2.0
}

/// Lanczos gamma approximation (g=7, n=9).
fn gamma(x: f64) -> f64 {
    if x < 0.5 {
        // Reflection formula: Gamma(1-z) * Gamma(z) = pi / sin(pi*z)
        return std::f64::consts::PI / ((std::f64::consts::PI * x).sin() * gamma(1.0 - x));
    }
    let x = x - 1.0;
    let p = [
        0.99999999999980993,
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ];
    let mut y = p[0];
    for (i, &coeff) in p.iter().enumerate().skip(1) {
        y += coeff / (x + i as f64);
    }
    let t = x + 7.5; // g + 0.5
    (2.0 * std::f64::consts::PI).sqrt() * t.powf(x + 0.5) * (-t).exp() * y
}

/// Estimate the spacetime dimension of an interval.
///
/// Uses a combined chain-volume + Myrheim-Meyer estimator.
/// Chain-volume: d ≈ log(n) / log(L), where L is the longest chain.
/// MM: ordering fraction → dimension via Gamma function inversion.
#[pyfunction]
pub fn myrheim_meyer_dimension(cs: &CausalSet, a: usize, b: usize) -> f64 {
    let elements = cs.interval(a, b);
    let n = elements.len();
    if n < 3 {
        return 0.0;
    }

    // Method 1: Chain-volume dimension estimator
    let longest = cs.longest_chain(a, b);
    let chain_dim = if longest >= 2 && n > longest {
        (n as f64).ln() / (longest as f64).ln()
    } else {
        0.0
    };

    // Method 2: MM ordering fraction
    let relations = cs.relations_in_interval(&elements);
    let total_pairs = n * (n - 1) / 2;
    let mm_dim = if total_pairs > 0 {
        let fraction = relations as f64 / total_pairs as f64;
        mm_fraction_to_dimension(fraction)
    } else {
        0.0
    };

    // Chain-volume primary, MM fallback
    if chain_dim > 0.5 {
        chain_dim
    } else if mm_dim > 0.0 {
        mm_dim
    } else {
        0.0
    }
}

// =============================================================================
// BENINCASA-DOWKER ACTION (DISCRETE CURVATURE)
// =============================================================================

/// Benincasa-Dowker coefficients for 2D.
fn bd_coefficients_2d() -> Vec<f64> {
    vec![2.0, -2.0, 1.0]
}

/// Benincasa-Dowker coefficients for 4D.
fn bd_coefficients_4d() -> Vec<f64> {
    vec![4.0 / 3.0, -8.0, 16.0, -64.0 / 3.0, 32.0 / 3.0]
}

/// Binomial coefficient C(n, k).
fn comb(n: usize, k: usize) -> usize {
    if k > n {
        return 0;
    }
    if k == 0 || k == n {
        return 1;
    }
    let k = k.min(n - k);
    let mut result: usize = 1;
    for i in 0..k {
        result = result * (n - i) / (i + 1);
    }
    result
}

/// Compute the Benincasa-Dowker action for an interval.
///
/// The BD action is a discrete approximation to the Einstein-Hilbert action.
/// For a flat manifold it converges to 0. Nonzero values indicate curvature.
#[pyfunction]
pub fn benincasa_dowker_action(
    cs: &CausalSet,
    a: usize,
    b: usize,
    target_dim: Option<usize>,
) -> f64 {
    let elements = cs.interval(a, b);
    let n = elements.len();
    if n < 3 {
        return 0.0;
    }

    let target_dim = target_dim.unwrap_or(2);
    let coeffs = if target_dim <= 2 {
        bd_coefficients_2d()
    } else {
        bd_coefficients_4d()
    };
    let max_k = coeffs.len();

    let mut action = 0.0;

    for &x in &elements {
        // Count futures of x within the interval
        let futures_in_interval: Vec<usize> = elements
            .iter()
            .filter(|&&e| e != x && cs.precedes(x, e))
            .copied()
            .collect();
        let nf = futures_in_interval.len();

        for k in 0..max_k.min(nf + 1) {
            if k == 0 {
                action += coeffs[0];
            } else {
                let n_k = comb(nf, k);
                action += coeffs[k] * n_k as f64;
            }
        }
    }

    action / n as f64
}

// =============================================================================
// GEOMETRIC SHEAF OVER THE CAUSAL CATEGORY
// =============================================================================

/// Section data: interval key -> GeometricData.
pub type SectionMap = BTreeMap<String, GeometricData>;

/// Build the Geometric Sheaf F: Caus(C)^op -> GrVect.
///
/// Assigns geometric data to each interval, with restriction maps
/// that re-compute on sub-intervals.
///
/// Returns: (sections map, list of (large_key, small_key) restriction pairs)
#[pyfunction]
#[pyo3(signature = (cs, max_intervals=200, min_interval_size=3))]
pub fn build_geometric_sheaf(
    cs: &CausalSet,
    max_intervals: usize,
    min_interval_size: usize,
) -> (BTreeMap<String, GeometricData>, Vec<(String, String)>) {
    let mut sections: BTreeMap<String, GeometricData> = BTreeMap::new();
    let mut interval_endpoints: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut count = 0;

    for a_ev in &cs.events {
        if count >= max_intervals {
            break;
        }
        for b_ev in &cs.events {
            if count >= max_intervals {
                break;
            }
            let a = a_ev.label;
            let b = b_ev.label;
            if a != b && cs.precedes(a, b) {
                let elems = cs.interval(a, b);
                if elems.len() < min_interval_size {
                    continue;
                }
                let key = format!("I({},{})", a, b);
                let dim = myrheim_meyer_dimension(cs, a, b);
                let curv = benincasa_dowker_action(cs, a, b, None);
                let chain = cs.longest_chain(a, b);
                let gdata = GeometricData {
                    volume: elems.len(),
                    dimension: dim,
                    curvature: curv,
                    chain_length: chain,
                };
                sections.insert(key.clone(), gdata);
                interval_endpoints.insert(key, (a, b));
                count += 1;
            }
        }
    }

    // Build restriction pairs (large ⊃ small)
    let keys: Vec<String> = interval_endpoints.keys().cloned().collect();
    let mut restrictions: Vec<(String, String)> = Vec::new();

    // Cache interval sets for subset checking
    let interval_sets: BTreeMap<String, HashSet<usize>> = keys
        .iter()
        .map(|k| {
            let (a, b) = interval_endpoints[k];
            let set: HashSet<usize> = cs.interval(a, b).into_iter().collect();
            (k.clone(), set)
        })
        .collect();

    for key_large in &keys {
        let large_set = &interval_sets[key_large];
        for key_small in &keys {
            if key_small == key_large {
                continue;
            }
            let small_set = &interval_sets[key_small];
            if small_set.is_subset(large_set) && small_set.len() < large_set.len() {
                restrictions.push((key_large.clone(), key_small.clone()));
            }
        }
    }

    (sections, restrictions)
}

// =============================================================================
// MINKOWSKI CAUSALITY
// =============================================================================

/// Check if p causally precedes q in Minkowski space.
///
/// p ≼ q iff (q[0] - p[0])^2 - sum((q[i] - p[i])^2 for i>=1) >= 0
/// and q[0] >= p[0].
#[pyfunction]
pub fn minkowski_precedes(p: Vec<f64>, q: Vec<f64>) -> bool {
    let dt = q[0] - p[0];
    if dt < 0.0 {
        return false;
    }
    let spatial_sq: f64 = p.iter().zip(q.iter()).skip(1).map(|(a, b)| (b - a).powi(2)).sum();
    dt * dt >= spatial_sq - 1e-12
}

// =============================================================================
// SPRINKLING: POISSON PROCESS ON MINKOWSKI SPACE
// =============================================================================

/// Simple LCG-based PRNG (deterministic, seedable, no external dep).
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Rng { state: seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407) }
    }

    fn next_u64(&mut self) -> u64 {
        // xorshift64
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        self.state
    }

    /// Uniform f64 in [lo, hi).
    fn uniform(&mut self, lo: f64, hi: f64) -> f64 {
        let t = (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64;
        lo + t * (hi - lo)
    }

    /// Uniform f64 in [0, 1).
    fn random(&mut self) -> f64 {
        self.uniform(0.0, 1.0)
    }
}

/// Generate a causal set by Poisson sprinkling into Minkowski space.
///
/// Randomly places n_points in a box in d-dimensional Minkowski spacetime,
/// then inherits the causal order with transitive closure.
#[pyfunction]
#[pyo3(signature = (n_points, dimension=2, box_size=1.0, seed=None))]
pub fn sprinkle_minkowski(
    n_points: usize,
    dimension: usize,
    box_size: f64,
    seed: Option<u64>,
) -> CausalSet {
    let mut rng = Rng::new(seed.unwrap_or(42));

    // Generate random points
    let mut points: Vec<Vec<f64>> = Vec::with_capacity(n_points);
    for _ in 0..n_points {
        let t = rng.uniform(0.0, box_size);
        let mut coords = vec![t];
        for _ in 1..dimension {
            coords.push(rng.uniform(-box_size / 2.0, box_size / 2.0));
        }
        points.push(coords);
    }

    // Sort by time coordinate
    points.sort_by(|a, b| a[0].partial_cmp(&b[0]).unwrap_or(std::cmp::Ordering::Equal));

    // Create events
    let events: Vec<CausalEvent> = points
        .iter()
        .enumerate()
        .map(|(i, p)| CausalEvent { label: i, coords: p.clone() })
        .collect();

    // Build causal relation using Minkowski metric
    let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
    for i in 0..points.len() {
        let mut successors = BTreeSet::new();
        for j in (i + 1)..points.len() {
            let dt = points[j][0] - points[i][0];
            if dt < 0.0 {
                continue;
            }
            let spatial_sq: f64 = points[i]
                .iter()
                .zip(points[j].iter())
                .skip(1)
                .map(|(a, b)| (b - a).powi(2))
                .sum();
            if dt * dt >= spatial_sq - 1e-12 {
                successors.insert(j);
            }
        }
        if !successors.is_empty() {
            relation.insert(i, successors);
        }
    }

    // Transitive closure (forward pass, since time-ordered)
    for i in 0..points.len() {
        let mut reachable: HashSet<usize> = relation
            .get(&i)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        let mut changed = true;
        while changed {
            changed = false;
            let mut new_reachable: HashSet<usize> = HashSet::new();
            for &j in &reachable {
                if let Some(succs) = relation.get(&j) {
                    for &k in succs {
                        if !reachable.contains(&k) {
                            new_reachable.insert(k);
                            changed = true;
                        }
                    }
                }
            }
            reachable.extend(new_reachable);
        }
        if !reachable.is_empty() {
            relation.insert(i, reachable.into_iter().collect());
        }
    }

    CausalSet { events, relation }
}

/// Generate a random DAG (not manifold-like) as a causal set.
///
/// Produces a poset with no geometric origin — noise control for tests.
#[pyfunction]
#[pyo3(signature = (n_points, edge_probability=0.3, seed=None))]
pub fn random_poset(n_points: usize, edge_probability: f64, seed: Option<u64>) -> CausalSet {
    let mut rng = Rng::new(seed.unwrap_or(42));

    let events: Vec<CausalEvent> = (0..n_points)
        .map(|i| CausalEvent { label: i, coords: Vec::new() })
        .collect();

    let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
    for i in 0..n_points {
        let mut successors = BTreeSet::new();
        for j in (i + 1)..n_points {
            if rng.random() < edge_probability {
                successors.insert(j);
            }
        }
        if !successors.is_empty() {
            relation.insert(i, successors);
        }
    }

    // Transitive closure
    for i in 0..n_points {
        let mut reachable: HashSet<usize> = relation
            .get(&i)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        let mut changed = true;
        while changed {
            changed = false;
            let mut new_reachable: HashSet<usize> = HashSet::new();
            for &j in &reachable {
                if let Some(succs) = relation.get(&j) {
                    for &k in succs {
                        if !reachable.contains(&k) {
                            new_reachable.insert(k);
                            changed = true;
                        }
                    }
                }
            }
            reachable.extend(new_reachable);
        }
        if !reachable.is_empty() {
            relation.insert(i, reachable.into_iter().collect());
        }
    }

    CausalSet { events, relation }
}

// =============================================================================
// MANIFOLD-LIKENESS VERDICT
// =============================================================================

/// The result of testing whether a causal set is manifold-like.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ManifoldLikenessVerdict {
    #[pyo3(get)]
    pub sheaf_is_consistent: bool,
    #[pyo3(get)]
    pub sheaf_tears: Vec<String>,

    #[pyo3(get)]
    pub dimension_estimates: Vec<f64>,
    #[pyo3(get)]
    pub dimension_mean: f64,
    #[pyo3(get)]
    pub dimension_variance: f64,

    #[pyo3(get)]
    pub curvature_estimates: Vec<f64>,
    #[pyo3(get)]
    pub curvature_mean: f64,
    #[pyo3(get)]
    pub curvature_variance: f64,

    #[pyo3(get)]
    pub kan_sandwich_widths: Vec<f64>,
    #[pyo3(get)]
    pub mean_sandwich_width: f64,

    #[pyo3(get)]
    pub is_manifold_like: bool,
    #[pyo3(get)]
    pub confidence: f64,
}

#[pymethods]
impl ManifoldLikenessVerdict {
    fn __repr__(&self) -> String {
        format!(
            "ManifoldLikenessVerdict(manifold={}, conf={:.3}, dim={:.2}±{:.2}, curv_var={:.1})",
            self.is_manifold_like,
            self.confidence,
            self.dimension_mean,
            self.dimension_variance.sqrt(),
            self.curvature_variance,
        )
    }

    fn jsonl(&self) -> HashMap<String, String> {
        let mut m = HashMap::new();
        m.insert("id".to_string(), "lambda-060-causal-verdict".to_string());
        m.insert("type".to_string(), "ManifoldLikenessVerdict".to_string());
        m.insert("tier".to_string(), "0".to_string());
        m.insert("is_manifold_like".to_string(), self.is_manifold_like.to_string());
        m.insert("confidence".to_string(), format!("{:.4}", self.confidence));
        m.insert("dimension_mean".to_string(), format!("{:.4}", self.dimension_mean));
        m.insert("dimension_variance".to_string(), format!("{:.4}", self.dimension_variance));
        m.insert("curvature_mean".to_string(), format!("{:.4}", self.curvature_mean));
        m.insert("mean_sandwich_width".to_string(), format!("{:.4}", self.mean_sandwich_width));
        m.insert("sheaf_tears".to_string(), self.sheaf_tears.len().to_string());
        m
    }
}

// =============================================================================
// MANIFOLD-LIKENESS TEST
// =============================================================================

/// Run the full manifold-likeness test for a causal set.
///
/// Combines:
/// 1. Sheaf descent (gluing consistency)
/// 2. Dimensional coherence (MM/chain-volume variance)
/// 3. Curvature coherence (Benincasa-Dowker variance)
/// 4. Kan sandwich width approximation
#[pyfunction]
#[pyo3(signature = (
    cs,
    dimension_variance_threshold=2.0,
    curvature_variance_threshold=50.0,
    sandwich_width_threshold=0.8,
    min_intervals=3
))]
pub fn manifold_likeness_test(
    cs: &CausalSet,
    dimension_variance_threshold: f64,
    curvature_variance_threshold: f64,
    sandwich_width_threshold: f64,
    min_intervals: usize,
) -> ManifoldLikenessVerdict {
    // Step 1: Build the geometric sheaf
    let (sections, restrictions) = build_geometric_sheaf(cs, 200, 3);

    if sections.len() < min_intervals {
        return ManifoldLikenessVerdict {
            sheaf_is_consistent: false,
            sheaf_tears: vec!["Too few intervals for meaningful test".to_string()],
            dimension_estimates: Vec::new(),
            dimension_mean: 0.0,
            dimension_variance: f64::INFINITY,
            curvature_estimates: Vec::new(),
            curvature_mean: 0.0,
            curvature_variance: f64::INFINITY,
            kan_sandwich_widths: Vec::new(),
            mean_sandwich_width: f64::INFINITY,
            is_manifold_like: false,
            confidence: 0.0,
        };
    }

    // Step 2: Sheaf descent check
    // Verify that restriction maps are consistent (geometric data agrees on overlaps)
    let mut tears: Vec<String> = Vec::new();
    for (large_key, small_key) in &restrictions {
        let large_gd = &sections[large_key];
        let small_gd = &sections[small_key];
        // Check dimensional consistency across restrictions
        if large_gd.dimension > 0.0 && small_gd.dimension > 0.0 {
            let dim_diff = (large_gd.dimension - small_gd.dimension).abs();
            if dim_diff > 2.0 {
                tears.push(format!(
                    "Dimension tear: {} (d={:.2}) vs {} (d={:.2})",
                    large_key, large_gd.dimension, small_key, small_gd.dimension
                ));
            }
        }
    }
    let is_consistent = tears.is_empty();

    // Step 3: Dimensional coherence
    let dim_estimates: Vec<f64> = sections
        .values()
        .map(|gd| gd.dimension)
        .filter(|&d| d > 0.0)
        .collect();
    let (dim_mean, dim_var) = if !dim_estimates.is_empty() {
        let mean = dim_estimates.iter().sum::<f64>() / dim_estimates.len() as f64;
        let var = dim_estimates.iter().map(|d| (d - mean).powi(2)).sum::<f64>()
            / dim_estimates.len() as f64;
        (mean, var)
    } else {
        (0.0, f64::INFINITY)
    };
    let dim_coherent = dim_var < dimension_variance_threshold;

    // Step 4: Curvature coherence
    let curv_estimates: Vec<f64> = sections.values().map(|gd| gd.curvature).collect();
    let (curv_mean, curv_var) = if !curv_estimates.is_empty() {
        let mean = curv_estimates.iter().sum::<f64>() / curv_estimates.len() as f64;
        let var = curv_estimates.iter().map(|c| (c - mean).powi(2)).sum::<f64>()
            / curv_estimates.len() as f64;
        (mean, var)
    } else {
        (0.0, f64::INFINITY)
    };
    let curv_coherent = curv_var < curvature_variance_threshold;

    // Step 5: Kan sandwich width approximation
    // Instead of full Kan extension (which requires the Python catkit kan_pair),
    // we approximate: for each event, measure the spread of dimension estimates
    // from intervals containing that event. Narrow spread ≈ small sandwich width.
    let max_kan_events = 15;
    let kan_sample: Vec<usize> = cs.events.iter().take(max_kan_events).map(|e| e.label).collect();

    let mut sandwich_widths: Vec<f64> = Vec::new();
    if kan_sample.len() >= 4 && dim_mean > 0.0 {
        // Parse section keys to find intervals containing each event
        let parsed_intervals: Vec<(usize, usize, &GeometricData)> = sections
            .iter()
            .filter_map(|(key, gd)| {
                let key = key.trim_start_matches("I(").trim_end_matches(')');
                let parts: Vec<&str> = key.split(',').collect();
                if parts.len() == 2 {
                    let a = parts[0].parse::<usize>().ok()?;
                    let b = parts[1].parse::<usize>().ok()?;
                    Some((a, b, gd))
                } else {
                    None
                }
            })
            .collect();

        for &e_label in &kan_sample {
            let local_dims: Vec<f64> = parsed_intervals
                .iter()
                .filter(|(a, b, _)| cs.precedes(*a, e_label) && cs.precedes(e_label, *b))
                .map(|(_, _, gd)| gd.dimension)
                .collect();

            if local_dims.is_empty() {
                continue;
            }
            let local_mean = local_dims.iter().sum::<f64>() / local_dims.len() as f64;
            let deviation = (local_mean - dim_mean).abs() / dim_mean.max(1.0);
            // Score = 1.0 - deviation; sandwich width ~ |Ran - Lan|
            // Approximate: width = 2 * deviation (symmetric bracket)
            let width = (2.0 * deviation).min(1.0);
            sandwich_widths.push(width);
        }
    }

    let mean_sw = if !sandwich_widths.is_empty() {
        sandwich_widths.iter().sum::<f64>() / sandwich_widths.len() as f64
    } else {
        f64::INFINITY
    };

    // Step 6: Overall verdict
    let is_manifold = is_consistent && dim_coherent && curv_coherent;

    // Confidence: product of individual sub-scores (pessimistic = min)
    let dim_score: f64 = (1.0 - dim_var / dimension_variance_threshold).max(0.0);
    let curv_score: f64 = (1.0 - curv_var / curvature_variance_threshold).max(0.0);
    let tear_score: f64 = if is_consistent { 1.0 } else { 0.0 };
    let sw_score: f64 = if mean_sw < f64::INFINITY {
        (1.0 - mean_sw / sandwich_width_threshold).max(0.0)
    } else {
        0.0
    };
    let confidence: f64 = tear_score.min(dim_score).min(curv_score).min(sw_score);

    ManifoldLikenessVerdict {
        sheaf_is_consistent: is_consistent,
        sheaf_tears: tears,
        dimension_estimates: dim_estimates,
        dimension_mean: dim_mean,
        dimension_variance: dim_var,
        curvature_estimates: curv_estimates,
        curvature_mean: curv_mean,
        curvature_variance: curv_var,
        kan_sandwich_widths: sandwich_widths,
        mean_sandwich_width: mean_sw,
        is_manifold_like: is_manifold,
        confidence,
    }
}

// =============================================================================
// TESTS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_chain() -> CausalSet {
        // 0 -> 1 -> 2 -> 3 -> 4 (total order, 5 elements)
        let events: Vec<CausalEvent> = (0..5)
            .map(|i| CausalEvent { label: i, coords: Vec::new() })
            .collect();
        let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
        // Transitive closure: i precedes all j > i
        for i in 0..5 {
            let succs: BTreeSet<usize> = ((i + 1)..5).collect();
            if !succs.is_empty() {
                relation.insert(i, succs);
            }
        }
        CausalSet { events, relation }
    }

    fn diamond_poset() -> CausalSet {
        // Diamond: 0 -> {1, 2} -> 3
        let events: Vec<CausalEvent> = (0..4)
            .map(|i| CausalEvent { label: i, coords: Vec::new() })
            .collect();
        let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
        relation.insert(0, [1, 2, 3].iter().copied().collect());
        relation.insert(1, [3].iter().copied().collect());
        relation.insert(2, [3].iter().copied().collect());
        CausalSet { events, relation }
    }

    // --- Primitives ---

    #[test]
    fn test_event_equality() {
        let e1 = CausalEvent { label: 0, coords: vec![1.0, 2.0] };
        let e2 = CausalEvent { label: 0, coords: vec![3.0, 4.0] };
        assert_eq!(e1, e2); // equality by label only
    }

    #[test]
    fn test_precedes_reflexive() {
        let cs = simple_chain();
        assert!(cs.precedes(2, 2));
    }

    #[test]
    fn test_precedes_chain() {
        let cs = simple_chain();
        assert!(cs.precedes(0, 4));
        assert!(cs.precedes(1, 3));
    }

    #[test]
    fn test_precedes_not_reverse() {
        let cs = simple_chain();
        assert!(!cs.precedes(4, 0));
    }

    #[test]
    fn test_interval_chain() {
        let cs = simple_chain();
        let iv = cs.interval(0, 4);
        assert_eq!(iv.len(), 5); // all 5 elements
    }

    #[test]
    fn test_interval_diamond() {
        let cs = diamond_poset();
        let iv = cs.interval(0, 3);
        assert_eq!(iv.len(), 4);
    }

    #[test]
    fn test_spacelike_no_relation() {
        let cs = diamond_poset();
        assert!(!cs.precedes(1, 2));
        assert!(!cs.precedes(2, 1));
    }

    #[test]
    fn test_longest_chain_total_order() {
        let cs = simple_chain();
        assert_eq!(cs.longest_chain(0, 4), 4);
    }

    #[test]
    fn test_longest_chain_diamond() {
        let cs = diamond_poset();
        assert_eq!(cs.longest_chain(0, 3), 2); // 0->1->3 or 0->2->3
    }

    #[test]
    fn test_relations_count() {
        let cs = simple_chain();
        let iv = cs.interval(0, 4);
        // Total order on 5 elements: C(5,2) = 10 non-reflexive relations
        assert_eq!(cs.relations_in_interval(&iv), 10);
    }

    // --- Minkowski ---

    #[test]
    fn test_timelike_future() {
        assert!(minkowski_precedes(vec![0.0, 0.0], vec![1.0, 0.0]));
    }

    #[test]
    fn test_lightlike() {
        assert!(minkowski_precedes(vec![0.0, 0.0], vec![1.0, 1.0]));
    }

    #[test]
    fn test_spacelike() {
        assert!(!minkowski_precedes(vec![0.0, 0.0], vec![0.5, 1.0]));
    }

    #[test]
    fn test_past_direction() {
        assert!(!minkowski_precedes(vec![1.0, 0.0], vec![0.0, 0.0]));
    }

    // --- Sprinkling ---

    #[test]
    fn test_sprinkle_correct_size() {
        let cs = sprinkle_minkowski(30, 2, 1.0, Some(42));
        assert_eq!(cs.size(), 30);
    }

    #[test]
    fn test_sprinkle_deterministic() {
        let cs1 = sprinkle_minkowski(20, 2, 1.0, Some(99));
        let cs2 = sprinkle_minkowski(20, 2, 1.0, Some(99));
        assert_eq!(cs1.events.len(), cs2.events.len());
        for (a, b) in cs1.events.iter().zip(cs2.events.iter()) {
            assert_eq!(a.coords, b.coords);
        }
    }

    #[test]
    fn test_sprinkle_has_relations() {
        let cs = sprinkle_minkowski(30, 2, 1.0, Some(42));
        let total_rels: usize = cs.relation.values().map(|s| s.len()).sum();
        assert!(total_rels > 0);
    }

    #[test]
    fn test_sprinkle_acyclic() {
        let cs = sprinkle_minkowski(20, 2, 1.0, Some(42));
        // Acyclic: no event precedes itself (non-reflexive)
        for e in &cs.events {
            let succs = cs.relation.get(&e.label);
            if let Some(s) = succs {
                assert!(!s.contains(&e.label), "Event {} has self-loop", e.label);
            }
        }
    }

    // --- Random poset ---

    #[test]
    fn test_random_poset_correct_size() {
        let cs = random_poset(30, 0.3, Some(42));
        assert_eq!(cs.size(), 30);
    }

    #[test]
    fn test_random_poset_no_coords() {
        let cs = random_poset(10, 0.3, Some(42));
        for e in &cs.events {
            assert!(e.coords.is_empty());
        }
    }

    #[test]
    fn test_random_poset_acyclic() {
        let cs = random_poset(20, 0.3, Some(42));
        for e in &cs.events {
            let succs = cs.relation.get(&e.label);
            if let Some(s) = succs {
                assert!(!s.contains(&e.label));
            }
        }
    }

    // --- Dimension estimator ---

    #[test]
    fn test_total_order_dimension() {
        let cs = simple_chain();
        let dim = myrheim_meyer_dimension(&cs, 0, 4);
        // Total order: d = 1 (all pairs related, fraction = 1.0)
        assert!(dim >= 0.5 && dim <= 2.0, "dim = {}", dim);
    }

    #[test]
    fn test_small_interval_returns_zero() {
        let cs = simple_chain();
        let dim = myrheim_meyer_dimension(&cs, 3, 4);
        assert_eq!(dim, 0.0); // only 2 elements
    }

    // --- BD action ---

    #[test]
    fn test_bd_small_interval() {
        let cs = simple_chain();
        let action = benincasa_dowker_action(&cs, 3, 4, None);
        assert_eq!(action, 0.0); // only 2 elements
    }

    // --- Geometric sheaf ---

    #[test]
    fn test_sheaf_has_sections() {
        let cs = sprinkle_minkowski(30, 2, 1.0, Some(42));
        let (sections, _) = build_geometric_sheaf(&cs, 200, 3);
        assert!(!sections.is_empty());
    }

    #[test]
    fn test_sections_have_positive_volume() {
        let cs = sprinkle_minkowski(20, 2, 1.0, Some(42));
        let (sections, _) = build_geometric_sheaf(&cs, 200, 3);
        for gd in sections.values() {
            assert!(gd.volume >= 3); // min_interval_size=3
        }
    }

    // --- Manifold-likeness ---

    #[test]
    fn test_sprinkled_is_manifold_like() {
        let cs = sprinkle_minkowski(40, 2, 1.0, Some(137));
        let verdict = manifold_likeness_test(&cs, 2.0, 50.0, 0.8, 3);
        assert!(
            verdict.is_manifold_like,
            "Expected manifold-like but got: {:?}",
            verdict
        );
        assert!(verdict.dimension_mean > 1.0, "dim_mean = {}", verdict.dimension_mean);
    }

    #[test]
    fn test_noise_is_not_manifold_like() {
        let cs = random_poset(40, 0.3, Some(137));
        let verdict = manifold_likeness_test(&cs, 2.0, 50.0, 0.8, 3);
        // Noise should have high curvature variance
        assert!(
            verdict.curvature_variance > 100.0,
            "curv_var = {}",
            verdict.curvature_variance
        );
        assert!(!verdict.is_manifold_like, "Noise should not be manifold-like: {:?}", verdict);
    }

    #[test]
    fn test_discrimination_power() {
        let manifold = sprinkle_minkowski(40, 2, 1.0, Some(137));
        let noise = random_poset(40, 0.3, Some(137));
        let v_manifold = manifold_likeness_test(&manifold, 2.0, 50.0, 0.8, 3);
        let v_noise = manifold_likeness_test(&noise, 2.0, 50.0, 0.8, 3);
        assert!(
            v_manifold.confidence > v_noise.confidence,
            "manifold conf={} should exceed noise conf={}",
            v_manifold.confidence,
            v_noise.confidence,
        );
    }

    // --- Gamma function ---

    #[test]
    fn test_gamma_integers() {
        // Gamma(n) = (n-1)! for positive integers
        assert!((gamma(1.0) - 1.0).abs() < 1e-10);
        assert!((gamma(2.0) - 1.0).abs() < 1e-10);
        assert!((gamma(3.0) - 2.0).abs() < 1e-10);
        assert!((gamma(4.0) - 6.0).abs() < 1e-10);
        assert!((gamma(5.0) - 24.0).abs() < 1e-8);
    }

    #[test]
    fn test_gamma_half() {
        // Gamma(0.5) = sqrt(pi)
        let expected = std::f64::consts::PI.sqrt();
        assert!((gamma(0.5) - expected).abs() < 1e-8, "gamma(0.5) = {}", gamma(0.5));
    }

    // --- Binomial ---

    #[test]
    fn test_comb() {
        assert_eq!(comb(5, 0), 1);
        assert_eq!(comb(5, 1), 5);
        assert_eq!(comb(5, 2), 10);
        assert_eq!(comb(5, 5), 1);
        assert_eq!(comb(10, 3), 120);
    }
}
// --- end source: omega_engine_v0/src__engines__causal_set.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026__causal_set.rs bytes=4741 sha256=b728f61c81614ca88c00bdb685d75a47d1c91ff9e5152b04e560e555ac4622ae
use crate::omega_engine::omega_engine_sbe::{DensityMatrix, C64};

/// Representation of a causal graph in quantum superposition.
/// The adjacency matrix is elevated to a density matrix to
/// handle entangled covering relations.
pub struct QuantumCausalSet {
    pub num_events: usize,
    pub amplitudes: DensityMatrix,
}

impl QuantumCausalSet {
    pub fn new(num_events: usize, amplitudes: DensityMatrix) -> Self {
        Self {
            num_events,
            amplitudes,
        }
    }
}

/// Generalized Coboundary trait over Quantum Posets
pub trait Coboundary {
    type State;

    /// The restriction map \rho_{b,a} conditioned on the amplitude of the causal link.
    /// Instead of boolean existence, incorporates amplitude |\psi|.
    fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State;

    /// Compute marginal inconsistency I(\rho) over the superposed topology
    fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sbe::{DensityMatrix, C64};

    struct BlackHoleDiagnostic;
    impl Coboundary for BlackHoleDiagnostic {
        type State = f64; // Using scalar entropy measure for Proof of Concept

        fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State {
            *from * link_amplitude.norm() // Amplitude actively controls information flow
        }

        fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64 {
            if local_states.is_empty() {
                return 0.0;
            }
            let mean: f64 = local_states.iter().sum::<f64>() / (local_states.len() as f64);
            let variance: f64 = local_states
                .iter()
                .map(|&s| (s - mean).powi(2))
                .sum::<f64>()
                / (local_states.len() as f64);
            variance.sqrt()
        }
    }

    #[test]
    fn test_black_hole_discriminator() {
        let dim = 2;
        let dm = DensityMatrix::from_bloch([0.8, 0.0, 0.0]);

        let causal_set = QuantumCausalSet::new(dim, dm);
        let diagnostic = BlackHoleDiagnostic;

        let interior_entropy = 100.0;
        let link_amp = causal_set.amplitudes.data[1]; // Horizon link

        let exterior_entropy = diagnostic.restrict(&interior_entropy, link_amp);
        let i_rho = diagnostic.compute_inconsistency(&[interior_entropy, exterior_entropy]);

        // Assert continuous Page Curve behavior (I(rho) remains stable over fuzzy base space)
        // No collapse to Boolean 0 or 1 required.
        assert!(i_rho > 10.0 && i_rho < 100.0);
    }

    #[test]
    fn test_quantum_causal_set_construction() {
        let dm = DensityMatrix::from_bloch([0.0, 0.0, 1.0]); // pure state |0>
        let qcs = QuantumCausalSet::new(3, dm);
        assert_eq!(qcs.num_events, 3);
        // Density matrix should be 2x2
        assert_eq!(qcs.amplitudes.data.len(), 4);
    }

    #[test]
    fn test_coboundary_restrict_zero_amplitude() {
        let diag = BlackHoleDiagnostic;
        let state = 50.0;
        let zero_amp = C64::new(0.0, 0.0);
        let restricted = diag.restrict(&state, zero_amp);
        assert_eq!(
            restricted, 0.0,
            "Zero amplitude should kill all information flow"
        );
    }

    #[test]
    fn test_coboundary_restrict_unit_amplitude() {
        let diag = BlackHoleDiagnostic;
        let state = 42.0;
        let unit_amp = C64::new(1.0, 0.0);
        let restricted = diag.restrict(&state, unit_amp);
        assert!(
            (restricted - 42.0).abs() < 1e-10,
            "Unit amplitude should preserve state"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_uniform() {
        let diag = BlackHoleDiagnostic;
        let uniform = vec![5.0, 5.0, 5.0, 5.0];
        let i_rho = diag.compute_inconsistency(&uniform);
        assert!(
            i_rho.abs() < 1e-10,
            "Uniform states should have zero inconsistency"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_empty() {
        let diag = BlackHoleDiagnostic;
        let i_rho = diag.compute_inconsistency(&[]);
        assert_eq!(
            i_rho, 0.0,
            "Empty state list should have zero inconsistency"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_single() {
        let diag = BlackHoleDiagnostic;
        let i_rho = diag.compute_inconsistency(&[100.0]);
        assert!(
            i_rho.abs() < 1e-10,
            "Single state should have zero inconsistency"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026__causal_set.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__causal_set.rs bytes=4095 sha256=6715b4881d55d1b70ec2ea9b6da0ab19054bf42886c41c03d757d9cb37f093b0
use crate::omega_engine::omega_engine_sbe::{DensityMatrix, C64};

pub struct QuantumCausalSet {
    pub num_events: usize,
    pub amplitudes: DensityMatrix,
}

impl QuantumCausalSet {
    pub fn new(num_events: usize, amplitudes: DensityMatrix) -> Self {
        Self {
            num_events,
            amplitudes,
        }
    }
}

pub trait Coboundary {
    type State;

    fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State;

    fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sbe::{DensityMatrix, C64};

    struct BlackHoleDiagnostic;
    impl Coboundary for BlackHoleDiagnostic {
        type State = f64; // Using scalar entropy measure for Proof of Concept

        fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State {
            *from * link_amplitude.norm() // Amplitude actively controls information flow
        }

        fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64 {
            if local_states.is_empty() {
                return 0.0;
            }
            let mean: f64 = local_states.iter().sum::<f64>() / (local_states.len() as f64);
            let variance: f64 = local_states
                .iter()
                .map(|&s| (s - mean).powi(2))
                .sum::<f64>()
                / (local_states.len() as f64);
            variance.sqrt()
        }
    }

    #[test]
    fn test_black_hole_discriminator() {
        let dim = 2;
        let dm = DensityMatrix::from_bloch([0.8, 0.0, 0.0]);

        let causal_set = QuantumCausalSet::new(dim, dm);
        let diagnostic = BlackHoleDiagnostic;

        let interior_entropy = 100.0;
        let link_amp = causal_set.amplitudes.data[1]; // Horizon link

        let exterior_entropy = diagnostic.restrict(&interior_entropy, link_amp);
        let i_rho = diagnostic.compute_inconsistency(&[interior_entropy, exterior_entropy]);

        assert!(i_rho > 10.0 && i_rho < 100.0);
    }

    #[test]
    fn test_quantum_causal_set_construction() {
        let dm = DensityMatrix::from_bloch([0.0, 0.0, 1.0]); // pure state |0>
        let qcs = QuantumCausalSet::new(3, dm);
        assert_eq!(qcs.num_events, 3);
        assert_eq!(qcs.amplitudes.data.len(), 4);
    }

    #[test]
    fn test_coboundary_restrict_zero_amplitude() {
        let diag = BlackHoleDiagnostic;
        let state = 50.0;
        let zero_amp = C64::new(0.0, 0.0);
        let restricted = diag.restrict(&state, zero_amp);
        assert_eq!(
            restricted, 0.0,
            "Zero amplitude should kill all information flow"
        );
    }

    #[test]
    fn test_coboundary_restrict_unit_amplitude() {
        let diag = BlackHoleDiagnostic;
        let state = 42.0;
        let unit_amp = C64::new(1.0, 0.0);
        let restricted = diag.restrict(&state, unit_amp);
        assert!(
            (restricted - 42.0).abs() < 1e-10,
            "Unit amplitude should preserve state"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_uniform() {
        let diag = BlackHoleDiagnostic;
        let uniform = vec![5.0, 5.0, 5.0, 5.0];
        let i_rho = diag.compute_inconsistency(&uniform);
        assert!(
            i_rho.abs() < 1e-10,
            "Uniform states should have zero inconsistency"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_empty() {
        let diag = BlackHoleDiagnostic;
        let i_rho = diag.compute_inconsistency(&[]);
        assert_eq!(
            i_rho, 0.0,
            "Empty state list should have zero inconsistency"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_single() {
        let diag = BlackHoleDiagnostic;
        let i_rho = diag.compute_inconsistency(&[100.0]);
        assert!(
            i_rho.abs() < 1e-10,
            "Single state should have zero inconsistency"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__causal_set.rs
// --- begin source: omega_engine_v0/src__catkit__causal_set.rs bytes=2568 sha256=05623348decba1db38725359f56cf13867a956ab6494a3df6960296e7a7a0b80
use crate::sbe::{DensityMatrix, C64};

/// Representation of a causal graph in quantum superposition.
/// The adjacency matrix is elevated to a density matrix to 
/// handle entangled covering relations.
pub struct QuantumCausalSet {
    pub num_events: usize,
    pub amplitudes: DensityMatrix,
}

impl QuantumCausalSet {
    pub fn new(num_events: usize, amplitudes: DensityMatrix) -> Self {
        Self { num_events, amplitudes }
    }
}

/// Generalized Coboundary trait over Quantum Posets
pub trait Coboundary {
    type State;

    /// The restriction map \rho_{b,a} conditioned on the amplitude of the causal link.
    /// Instead of boolean existence, incorporates amplitude |\psi|.
    fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State;
    
    /// Compute marginal inconsistency I(\rho) over the superposed topology
    fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sbe::{DensityMatrix, C64};

    struct BlackHoleDiagnostic;
    impl Coboundary for BlackHoleDiagnostic {
        type State = f64; // Using scalar entropy measure for Proof of Concept

        fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State {
            *from * link_amplitude.norm() // Amplitude actively controls information flow
        }

        fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64 {
            if local_states.is_empty() { return 0.0; }
            let mean: f64 = local_states.iter().sum::<f64>() / (local_states.len() as f64);
            let variance: f64 = local_states.iter().map(|&s| (s - mean).powi(2)).sum::<f64>() / (local_states.len() as f64);
            variance.sqrt() 
        }
    }

    #[test]
    fn test_black_hole_discriminator() {
        let dim = 2;
        let dm = DensityMatrix::from_bloch([0.8, 0.0, 0.0]);

        let causal_set = QuantumCausalSet::new(dim, dm);
        let diagnostic = BlackHoleDiagnostic;

        let interior_entropy = 100.0;
        let link_amp = causal_set.amplitudes.data[1]; // Horizon link
        
        let exterior_entropy = diagnostic.restrict(&interior_entropy, link_amp);
        let i_rho = diagnostic.compute_inconsistency(&[interior_entropy, exterior_entropy]);
        
        // Assert continuous Page Curve behavior (I(rho) remains stable over fuzzy base space)
        // No collapse to Boolean 0 or 1 required.
        assert!(i_rho > 10.0 && i_rho < 100.0);
    }
}
// --- end source: omega_engine_v0/src__catkit__causal_set.rs
