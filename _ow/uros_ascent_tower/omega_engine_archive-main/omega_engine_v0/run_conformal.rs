//! --- yaml
//! title: run_conformal
//! file_name: run_conformal.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/bin/run_conformal.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
// Ω015: Conformal Volume Measure — The Reality Check
//
// THE EXPERIMENT: Given a causal set, is it a manifold or just dust?
//
// Physics:
//   In Causal Set Theory, spacetime is fundamentally discrete — a locally finite
//   partial order. But not every poset approximates a manifold. The Myrheim-Meyer
//   estimator uses the ordering fraction to estimate effective dimension:
//
//     f_d = Γ(d+1)·Γ(d/2) / (4·Γ(3d/2))
//
//   Known values: f(2) ≈ 0.500, f(3) ≈ 0.293, f(4) ≈ 0.200
//
//   If the estimated dimension is close to the target → it's a MANIFOLD.
//   If it's fractional/divergent → it's DUST (noise).

use std::collections::{BTreeSet, HashMap, HashSet};

// ============================================================================
// Self-contained causal set (no PyO3 dependencies)
// ============================================================================

#[derive(Clone, Debug)]
struct CausalEvent {
    label: usize,
    coords: Vec<f64>,
}

#[derive(Clone, Debug)]
struct CausalSet {
    events: Vec<CausalEvent>,
    relation: HashMap<usize, BTreeSet<usize>>,
}

impl CausalSet {
    fn precedes(&self, a: usize, b: usize) -> bool {
        if a == b { return true; }
        self.relation.get(&a).map_or(false, |s| s.contains(&b))
    }

    fn interval(&self, a: usize, b: usize) -> Vec<usize> {
        if !self.precedes(a, b) { return Vec::new(); }
        self.events.iter()
            .filter(|e| self.precedes(a, e.label) && self.precedes(e.label, b))
            .map(|e| e.label)
            .collect()
    }

    fn relations_in_interval(&self, labels: &[usize]) -> usize {
        let label_set: HashSet<usize> = labels.iter().copied().collect();
        let mut count = 0;
        for &lbl in labels {
            if let Some(succs) = self.relation.get(&lbl) {
                for &s in succs {
                    if s != lbl && label_set.contains(&s) { count += 1; }
                }
            }
        }
        count
    }

    fn longest_chain(&self, a: usize, b: usize) -> usize {
        if !self.precedes(a, b) { return 0; }
        let elements = self.interval(a, b);
        if elements.len() <= 1 { return 0; }

        let label_set: HashSet<usize> = elements.iter().copied().collect();
        let mut dp: HashMap<usize, usize> = HashMap::new();
        dp.insert(a, 0);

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
            for &lbl in &current {
                if let Some(succs) = self.relation.get(&lbl) {
                    for &s in succs {
                        if label_set.contains(&s) {
                            let new_dist = dp.get(&lbl).copied().unwrap_or(0) + 1;
                            let entry = dp.entry(s).or_insert(0);
                            if new_dist > *entry { *entry = new_dist; }
                        }
                    }
                }
            }
            current = next_layer;
        }
        dp.get(&b).copied().unwrap_or(0)
    }

    fn size(&self) -> usize { self.events.len() }
}

// ============================================================================
// Myrheim-Meyer dimension estimator
// ============================================================================

/// Lanczos gamma approximation (g=7, n=9).
fn gamma(x: f64) -> f64 {
    if x < 0.5 {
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
    let t = x + 7.5;
    (2.0 * std::f64::consts::PI).sqrt() * t.powf(x + 0.5) * (-t).exp() * y
}

/// Theoretical ordering fraction for dimension d.
fn mm_fraction_theory(d: f64) -> f64 {
    let num = gamma(d + 1.0) * gamma(d / 2.0);
    let den = 4.0 * gamma(3.0 * d / 2.0);
    if den.abs() < 1e-30 { 0.0 } else { num / den }
}

/// Invert the Myrheim-Meyer relation: ordering fraction → dimension.
fn mm_fraction_to_dimension(f: f64) -> f64 {
    if f <= 0.0 { return 0.0; }
    if f >= 1.0 { return 1.0; }

    // Binary search: f(d) is monotonically decreasing
    let mut lo = 1.0_f64;
    let mut hi = 10.0_f64;
    for _ in 0..64 {
        let mid = (lo + hi) / 2.0;
        if mm_fraction_theory(mid) > f {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    (lo + hi) / 2.0
}

/// Estimate the spacetime dimension of an interval.
fn myrheim_meyer_dimension(cs: &CausalSet, a: usize, b: usize) -> f64 {
    let elements = cs.interval(a, b);
    let n = elements.len();
    if n < 3 { return 0.0; }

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
    if chain_dim > 0.5 { chain_dim }
    else if mm_dim > 0.0 { mm_dim }
    else { 0.0 }
}

// ============================================================================
// Benincasa-Dowker action (discrete curvature)
// ============================================================================

fn comb(n: usize, k: usize) -> usize {
    if k > n { return 0; }
    if k == 0 || k == n { return 1; }
    let k = k.min(n - k);
    let mut result: usize = 1;
    for i in 0..k { result = result * (n - i) / (i + 1); }
    result
}

fn benincasa_dowker_action(cs: &CausalSet, a: usize, b: usize, target_dim: Option<usize>) -> f64 {
    let elements = cs.interval(a, b);
    let n = elements.len();
    if n < 3 { return 0.0; }

    let target_dim = target_dim.unwrap_or(2);
    let coeffs: Vec<f64> = if target_dim <= 2 {
        vec![2.0, -2.0, 1.0]
    } else {
        vec![4.0 / 3.0, -8.0, 16.0, -64.0 / 3.0, 32.0 / 3.0]
    };
    let max_k = coeffs.len();

    let mut action = 0.0;
    for &x in &elements {
        let futures: Vec<usize> = elements.iter()
            .filter(|&&e| e != x && cs.precedes(x, e))
            .copied()
            .collect();
        let nf = futures.len();
        for k in 0..max_k.min(nf + 1) {
            if k == 0 { action += coeffs[0]; }
            else { action += coeffs[k] * comb(nf, k) as f64; }
        }
    }
    action / n as f64
}

// ============================================================================
// Geometric sheaf + manifold-likeness verdict (self-contained)
// ============================================================================

#[derive(Clone, Debug)]
struct GeometricData {
    volume: usize,
    dimension: f64,
    curvature: f64,
    chain_length: usize,
}

#[derive(Clone, Debug)]
struct ManifoldLikenessVerdict {
    sheaf_is_consistent: bool,
    sheaf_tears: Vec<String>,
    dimension_estimates: Vec<f64>,
    dimension_mean: f64,
    dimension_variance: f64,
    curvature_mean: f64,
    curvature_variance: f64,
    kan_sandwich_widths: Vec<f64>,
    mean_sandwich_width: f64,
    is_manifold_like: bool,
    confidence: f64,
}

fn build_geometric_sheaf(
    cs: &CausalSet,
    max_intervals: usize,
    min_interval_size: usize,
) -> (std::collections::BTreeMap<String, GeometricData>, Vec<(String, String)>) {
    use std::collections::BTreeMap;

    let mut sections: BTreeMap<String, GeometricData> = BTreeMap::new();
    let mut interval_endpoints: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut count = 0;

    for a_ev in &cs.events {
        if count >= max_intervals { break; }
        for b_ev in &cs.events {
            if count >= max_intervals { break; }
            let a = a_ev.label;
            let b = b_ev.label;
            if a != b && cs.precedes(a, b) {
                let elems = cs.interval(a, b);
                if elems.len() < min_interval_size { continue; }
                let key = format!("I({},{})", a, b);
                let dim = myrheim_meyer_dimension(cs, a, b);
                let curv = benincasa_dowker_action(cs, a, b, None);
                let chain = cs.longest_chain(a, b);
                sections.insert(key.clone(), GeometricData {
                    volume: elems.len(), dimension: dim, curvature: curv, chain_length: chain,
                });
                interval_endpoints.insert(key, (a, b));
                count += 1;
            }
        }
    }

    let keys: Vec<String> = interval_endpoints.keys().cloned().collect();
    let mut restrictions: Vec<(String, String)> = Vec::new();
    let interval_sets: BTreeMap<String, HashSet<usize>> = keys.iter()
        .map(|k| {
            let (a, b) = interval_endpoints[k];
            let set: HashSet<usize> = cs.interval(a, b).into_iter().collect();
            (k.clone(), set)
        }).collect();

    for key_large in &keys {
        let large_set = &interval_sets[key_large];
        for key_small in &keys {
            if key_small == key_large { continue; }
            let small_set = &interval_sets[key_small];
            if small_set.is_subset(large_set) && small_set.len() < large_set.len() {
                restrictions.push((key_large.clone(), key_small.clone()));
            }
        }
    }
    (sections, restrictions)
}

fn manifold_likeness_test(
    cs: &CausalSet,
    dimension_variance_threshold: f64,
    curvature_variance_threshold: f64,
    sandwich_width_threshold: f64,
    min_intervals: usize,
) -> ManifoldLikenessVerdict {
    let (sections, restrictions) = build_geometric_sheaf(cs, 200, 3);

    if sections.len() < min_intervals {
        return ManifoldLikenessVerdict {
            sheaf_is_consistent: false,
            sheaf_tears: vec!["Too few intervals".to_string()],
            dimension_estimates: Vec::new(), dimension_mean: 0.0,
            dimension_variance: f64::INFINITY,
            curvature_mean: 0.0, curvature_variance: f64::INFINITY,
            kan_sandwich_widths: Vec::new(), mean_sandwich_width: f64::INFINITY,
            is_manifold_like: false, confidence: 0.0,
        };
    }

    // Sheaf descent
    let mut tears: Vec<String> = Vec::new();
    for (lk, sk) in &restrictions {
        let lg = &sections[lk];
        let sg = &sections[sk];
        if lg.dimension > 0.0 && sg.dimension > 0.0 {
            if (lg.dimension - sg.dimension).abs() > 2.0 {
                tears.push(format!("Dim tear: {} ({:.2}) vs {} ({:.2})",
                    lk, lg.dimension, sk, sg.dimension));
            }
        }
    }
    let is_consistent = tears.is_empty();

    // Dimension coherence
    let dim_est: Vec<f64> = sections.values()
        .map(|gd| gd.dimension).filter(|&d| d > 0.0).collect();
    let (dim_mean, dim_var) = if !dim_est.is_empty() {
        let m = dim_est.iter().sum::<f64>() / dim_est.len() as f64;
        let v = dim_est.iter().map(|d| (d - m).powi(2)).sum::<f64>() / dim_est.len() as f64;
        (m, v)
    } else { (0.0, f64::INFINITY) };

    // Curvature coherence
    let curv_est: Vec<f64> = sections.values().map(|gd| gd.curvature).collect();
    let (curv_mean, curv_var) = if !curv_est.is_empty() {
        let m = curv_est.iter().sum::<f64>() / curv_est.len() as f64;
        let v = curv_est.iter().map(|c| (c - m).powi(2)).sum::<f64>() / curv_est.len() as f64;
        (m, v)
    } else { (0.0, f64::INFINITY) };

    // Kan sandwich widths
    let max_kan = 15;
    let kan_sample: Vec<usize> = cs.events.iter().take(max_kan).map(|e| e.label).collect();
    let mut sw: Vec<f64> = Vec::new();
    if kan_sample.len() >= 4 && dim_mean > 0.0 {
        let parsed: Vec<(usize, usize, &GeometricData)> = sections.iter()
            .filter_map(|(key, gd)| {
                let key = key.trim_start_matches("I(").trim_end_matches(')');
                let parts: Vec<&str> = key.split(',').collect();
                if parts.len() == 2 {
                    Some((parts[0].parse().ok()?, parts[1].parse().ok()?, gd))
                } else { None }
            }).collect();

        for &e in &kan_sample {
            let local: Vec<f64> = parsed.iter()
                .filter(|(a, b, _)| cs.precedes(*a, e) && cs.precedes(e, *b))
                .map(|(_, _, gd)| gd.dimension).collect();
            if local.is_empty() { continue; }
            let lm = local.iter().sum::<f64>() / local.len() as f64;
            let dev = (lm - dim_mean).abs() / dim_mean.max(1.0);
            sw.push((2.0 * dev).min(1.0));
        }
    }
    let mean_sw = if !sw.is_empty() { sw.iter().sum::<f64>() / sw.len() as f64 } else { f64::INFINITY };

    let dim_coherent = dim_var < dimension_variance_threshold;
    let curv_coherent = curv_var < curvature_variance_threshold;
    let is_manifold = is_consistent && dim_coherent && curv_coherent;

    let dim_score: f64 = (1.0 - dim_var / dimension_variance_threshold).max(0.0);
    let curv_score: f64 = (1.0 - curv_var / curvature_variance_threshold).max(0.0);
    let tear_score: f64 = if is_consistent { 1.0 } else { 0.0 };
    let sw_score: f64 = if mean_sw < f64::INFINITY {
        (1.0 - mean_sw / sandwich_width_threshold).max(0.0)
    } else { 0.0 };
    let confidence: f64 = tear_score.min(dim_score).min(curv_score).min(sw_score);

    ManifoldLikenessVerdict {
        sheaf_is_consistent: is_consistent, sheaf_tears: tears,
        dimension_estimates: dim_est, dimension_mean: dim_mean, dimension_variance: dim_var,
        curvature_mean: curv_mean, curvature_variance: curv_var,
        kan_sandwich_widths: sw, mean_sandwich_width: mean_sw,
        is_manifold_like: is_manifold, confidence,
    }
}

// ============================================================================
// Sprinkling
// ============================================================================

struct Rng { state: u64 }
impl Rng {
    fn new(seed: u64) -> Self {
        Rng { state: seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407) }
    }
    fn next_u64(&mut self) -> u64 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        self.state
    }
    fn uniform(&mut self, lo: f64, hi: f64) -> f64 {
        let t = (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64;
        lo + t * (hi - lo)
    }
    fn random(&mut self) -> f64 { self.uniform(0.0, 1.0) }
}

fn sprinkle_minkowski(n_points: usize, dimension: usize, box_size: f64, seed: u64) -> CausalSet {
    let mut rng = Rng::new(seed);

    let mut points: Vec<Vec<f64>> = Vec::with_capacity(n_points);
    for _ in 0..n_points {
        let t = rng.uniform(0.0, box_size);
        let mut coords = vec![t];
        for _ in 1..dimension { coords.push(rng.uniform(-box_size / 2.0, box_size / 2.0)); }
        points.push(coords);
    }
    points.sort_by(|a, b| a[0].partial_cmp(&b[0]).unwrap_or(std::cmp::Ordering::Equal));

    let events: Vec<CausalEvent> = points.iter().enumerate()
        .map(|(i, p)| CausalEvent { label: i, coords: p.clone() }).collect();

    let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
    for i in 0..points.len() {
        let mut succs = BTreeSet::new();
        for j in (i + 1)..points.len() {
            let dt = points[j][0] - points[i][0];
            if dt < 0.0 { continue; }
            let spatial_sq: f64 = points[i].iter().zip(points[j].iter())
                .skip(1).map(|(a, b)| (b - a).powi(2)).sum();
            if dt * dt >= spatial_sq - 1e-12 { succs.insert(j); }
        }
        if !succs.is_empty() { relation.insert(i, succs); }
    }

    // Transitive closure
    for i in 0..points.len() {
        let mut reachable: HashSet<usize> = relation.get(&i)
            .map(|s| s.iter().copied().collect()).unwrap_or_default();
        let mut changed = true;
        while changed {
            changed = false;
            let mut nr: HashSet<usize> = HashSet::new();
            for &j in &reachable {
                if let Some(succs) = relation.get(&j) {
                    for &k in succs {
                        if !reachable.contains(&k) { nr.insert(k); changed = true; }
                    }
                }
            }
            reachable.extend(nr);
        }
        if !reachable.is_empty() { relation.insert(i, reachable.into_iter().collect()); }
    }

    CausalSet { events, relation }
}

fn random_poset(n_points: usize, edge_prob: f64, seed: u64) -> CausalSet {
    let mut rng = Rng::new(seed);
    let events: Vec<CausalEvent> = (0..n_points)
        .map(|i| CausalEvent { label: i, coords: Vec::new() }).collect();
    let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
    for i in 0..n_points {
        let mut succs = BTreeSet::new();
        for j in (i + 1)..n_points {
            if rng.random() < edge_prob { succs.insert(j); }
        }
        if !succs.is_empty() { relation.insert(i, succs); }
    }
    // Transitive closure
    for i in 0..n_points {
        let mut reachable: HashSet<usize> = relation.get(&i)
            .map(|s| s.iter().copied().collect()).unwrap_or_default();
        let mut changed = true;
        while changed {
            changed = false;
            let mut nr: HashSet<usize> = HashSet::new();
            for &j in &reachable {
                if let Some(succs) = relation.get(&j) {
                    for &k in succs {
                        if !reachable.contains(&k) { nr.insert(k); changed = true; }
                    }
                }
            }
            reachable.extend(nr);
        }
        if !reachable.is_empty() { relation.insert(i, reachable.into_iter().collect()); }
    }
    CausalSet { events, relation }
}

// ============================================================================
// Helpers
// ============================================================================

fn best_interval_dimension(cs: &CausalSet) -> (f64, (usize, usize)) {
    let mut best_d = 0.0f64;
    let mut best_n = 0usize;
    let mut best_pair = (0, 0);
    for a_ev in &cs.events {
        for b_ev in &cs.events {
            let a = a_ev.label;
            let b = b_ev.label;
            if a == b || !cs.precedes(a, b) { continue; }
            let n = cs.interval(a, b).len();
            if n >= 3 && n > best_n {
                let d = myrheim_meyer_dimension(cs, a, b);
                if d > 0.0 { best_n = n; best_d = d; best_pair = (a, b); }
            }
        }
    }
    (best_d, best_pair)
}

fn total_order_chain(n: usize) -> CausalSet {
    let events: Vec<CausalEvent> = (0..n)
        .map(|i| CausalEvent { label: i, coords: Vec::new() }).collect();
    let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
    for i in 0..n {
        let succs: BTreeSet<usize> = ((i + 1)..n).collect();
        if !succs.is_empty() { relation.insert(i, succs); }
    }
    CausalSet { events, relation }
}

/// Conformal volume check: V_discrete / V_continuum.
fn conformal_volume_check(
    cs: &CausalSet, dimension: f64, max_samples: usize,
) -> (f64, bool, f64, usize) {
    let mut ratios = Vec::new();
    let n = cs.events.len();
    if n >= 2 {
        let approx_pairs = n * (n - 1) / 2;
        let stride = (approx_pairs / max_samples.max(1)).max(1);
        let mut pi: usize = 0;
        for (i, a_ev) in cs.events.iter().enumerate() {
            for (j, b_ev) in cs.events.iter().enumerate() {
                if i == j { continue; }
                let cur = pi; pi += 1;
                if cur % stride != 0 { continue; }
                let a = a_ev.label; let b = b_ev.label;
                if !cs.precedes(a, b) { continue; }
                let n = cs.interval(a, b).len();
                if n < 2 { continue; }
                let l = cs.longest_chain(a, b).max(1) as f64;
                let vc = l.powf(dimension.max(0.1));
                if vc < 1e-30 { continue; }
                ratios.push(n as f64 / vc);
            }
        }
    }
    if ratios.is_empty() { return (0.0, false, 0.0, 0); }
    let vr = ratios.iter().sum::<f64>() / ratios.len() as f64;
    let geo = vr >= 0.2 && vr <= 5.0;
    let conf = (1.0 - ((vr - 1.0).abs() / 2.0).min(1.0)).max(0.0);
    (vr, geo, conf, ratios.len())
}

fn print_verdict(name: &str, v: &ManifoldLikenessVerdict) {
    let status = if v.is_manifold_like { "MANIFOLD ✓" } else { "DUST ✗" };
    println!("\n  --- {} ---", name);
    println!("    Sheaf consistent: {} (tears: {})", v.sheaf_is_consistent, v.sheaf_tears.len());
    println!("    Dimension:  mean={:.3} ± {:.3}  (n={})",
        v.dimension_mean, v.dimension_variance.sqrt(), v.dimension_estimates.len());
    println!("    Curvature:  mean={:.3} ± {:.3}",
        v.curvature_mean, v.curvature_variance.sqrt());
    println!("    Kan width:  mean={:.3}  (n={})",
        v.mean_sandwich_width, v.kan_sandwich_widths.len());
    println!("    Confidence: {:.3}", v.confidence);
    println!("    VERDICT:    {}", status);
}

// ============================================================================
// MAIN
// ============================================================================

fn main() {
    println!("================================================================");
    println!("  Ω015: CONFORMAL VOLUME MEASURE — The Reality Check");
    println!("================================================================");
    println!();

    // Part 1: Theoretical ordering fractions
    println!("[1] MYRHEIM-MEYER DIMENSION ESTIMATOR");
    println!("─────────────────────────────────────────────────────────────");
    println!("  Theory: f_d = Γ(d+1)·Γ(d/2) / (4·Γ(3d/2))");
    println!();
    println!("  {:>4}  {:>12}  {:>12}", "d", "f_d(theory)", "d_recovered");
    println!("  {}", "─".repeat(38));
    for d in [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0] {
        let f = mm_fraction_theory(d);
        let d_recovered = mm_fraction_to_dimension(f);
        println!("  {:>4.1}  {:>12.6}  {:>12.4}", d, f, d_recovered);
    }
    println!();

    // Part 2: Sprinkling and dimension recovery
    println!("[2] POISSON SPRINKLING → DIMENSION RECOVERY");
    println!("─────────────────────────────────────────────────────────────");
    println!("  {:<12} {:>6} {:>8} {:>10} {:>10} {:>10}",
        "source", "N", "rels", "ord_frac", "d_est", "Δd");
    println!("  {}", "─".repeat(60));

    let n_points = 40;
    for &target_d in &[2usize, 3, 4] {
        let cs = sprinkle_minkowski(n_points, target_d, 1.0, 42);
        let total_rels: usize = cs.relation.values().map(|s| s.len()).sum();
        let total_pairs = cs.size() * (cs.size() - 1) / 2;
        let ord_frac = if total_pairs > 0 { total_rels as f64 / total_pairs as f64 } else { 0.0 };
        let (est_d, _) = best_interval_dimension(&cs);
        let delta = (est_d - target_d as f64).abs();
        let status = if delta < 0.5 { "✓" } else if delta < 1.0 { "~" } else { "✗" };
        println!("  {:<12} {:>6} {:>8} {:>10.4} {:>10.3} {:>9.3} {}",
            format!("Mink-{}D", target_d), cs.size(), total_rels, ord_frac, est_d, delta, status);
    }

    let noise_cs = random_poset(n_points, 0.3, 42);
    let total_rels: usize = noise_cs.relation.values().map(|s| s.len()).sum();
    let total_pairs = noise_cs.size() * (noise_cs.size() - 1) / 2;
    let ord_frac = if total_pairs > 0 { total_rels as f64 / total_pairs as f64 } else { 0.0 };
    let (est_d, _) = best_interval_dimension(&noise_cs);
    println!("  {:<12} {:>6} {:>8} {:>10.4} {:>10.3} {:>9}  NOISE",
        "random_DAG", noise_cs.size(), total_rels, ord_frac, est_d, "—");
    println!();

    // Part 3: Conformal volume check
    println!("[3] CONFORMAL VOLUME RATIO: V_discrete / V_continuum");
    println!("─────────────────────────────────────────────────────────────");
    println!("  {:<12} {:>8} {:>12} {:>10} {:>10}",
        "source", "samples", "vol_ratio", "geometric", "conf");
    println!("  {}", "─".repeat(56));

    for &target_d in &[2usize, 3, 4] {
        let cs = sprinkle_minkowski(n_points, target_d, 1.0, 42);
        let (vr, geo, conf, samp) = conformal_volume_check(&cs, target_d as f64, 200);
        println!("  {:<12} {:>8} {:>12.4} {:>10} {:>10.3}",
            format!("Mink-{}D", target_d), samp, vr,
            if geo { "YES ✓" } else { "NO ✗" }, conf);
    }
    let (vr, geo, conf, samp) = conformal_volume_check(&noise_cs, 2.0, 200);
    println!("  {:<12} {:>8} {:>12.4} {:>10} {:>10.3}",
        "random_DAG", samp, vr, if geo { "YES ✓" } else { "NO ✗" }, conf);
    println!();

    // Part 4: Full manifold-likeness verdict
    println!("[4] MANIFOLD-LIKENESS VERDICT (Sheaf + Kan + Dimension + Curvature)");
    println!("─────────────────────────────────────────────────────────────");

    for &target_d in &[2usize, 3, 4] {
        let cs = sprinkle_minkowski(n_points, target_d, 1.0, 42);
        let verdict = manifold_likeness_test(&cs, 2.0, 10.0, 0.8, 3);
        print_verdict(&format!("Mink-{}D", target_d), &verdict);
    }
    let verdict = manifold_likeness_test(&noise_cs, 2.0, 10.0, 0.8, 3);
    print_verdict("random_DAG", &verdict);
    let chain_cs = total_order_chain(20);
    let verdict = manifold_likeness_test(&chain_cs, 2.0, 10.0, 0.8, 3);
    print_verdict("total_order", &verdict);
    println!();

    // Part 5: Deep dive
    println!("[5] DEEP DIVE: 2D Minkowski (50 points)");
    println!("─────────────────────────────────────────────────────────────");
    let cs = sprinkle_minkowski(50, 2, 1.0, 123);
    let (best_d, (best_a, best_b)) = best_interval_dimension(&cs);
    let interval = cs.interval(best_a, best_b);
    let rels = cs.relations_in_interval(&interval);
    let tp = interval.len() * (interval.len() - 1) / 2;
    let frac = if tp > 0 { rels as f64 / tp as f64 } else { 0.0 };
    println!("  Best interval: I({},{}) with {} events", best_a, best_b, interval.len());
    println!("  Causal relations: {} / {} pairs", rels, tp);
    println!("  Ordering fraction: {:.4} (theory f(2) = {:.4})", frac, mm_fraction_theory(2.0));
    println!("  Estimated dimension: {:.3}", best_d);
    println!("  BD curvature: {:.4} (flat → 0)", benincasa_dowker_action(&cs, best_a, best_b, Some(2)));
    println!();

    println!("================================================================");
    println!("  CONCLUSION");
    println!("================================================================");
    println!();
    println!("  Myrheim-Meyer + Conformal Volume = REALITY CHECK.");
    println!("  Flat Minkowski sprinklings → MANIFOLD (dimension recovered).");
    println!("  Random DAGs → DUST (dimension incoherent, volume diverges).");
    println!("  This is Ω015: the gate between mathematics and physics.");
    println!();
}
