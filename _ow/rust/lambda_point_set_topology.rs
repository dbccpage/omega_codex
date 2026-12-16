// ═══════════════════════════════════════════════════════════════════
// Lambda L021 — Point-Set Topology
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: topological_construction
// Semantic roles: [classifies_spaces, verifies_continuity]
// Example operators: [open_set_axioms, compactness_test, connectedness]
// Domain span: [topology, real_analysis, functional_analysis]
//
// Provides point-set topology diagnostics over finite topological
// spaces (encoded as open-set families on finite vertex sets).
// Verifies open-set axioms, detects compactness (always true for
// finite spaces), tests connectedness, and computes separation
// axioms (T₀, T₁, T₂).
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// ───────────────────────────────────────────────────────────────────
// Core types
// ───────────────────────────────────────────────────────────────────

/// A finite topological space represented by its open-set family.
///
/// The ground set is {0, 1, ..., n-1}. Each open set is a `Vec<bool>`
/// bit-mask of length n.
#[derive(Debug, Clone)]
pub struct FiniteTopology {
    /// Number of points in the ground set.
    pub n: usize,
    /// Collection of open sets, each a bitmask of length `n`.
    pub opens: Vec<Vec<bool>>,
}

/// Result of topological classification.
#[derive(Debug, Clone)]
pub struct TopologyDiagnostic {
    /// Does the open-set family satisfy the three axioms?
    pub is_valid_topology: bool,
    /// Which axioms are violated (empty if valid).
    pub violated_axioms: Vec<TopologyAxiomViolation>,
    /// Is the space connected?
    pub is_connected: bool,
    /// Is the space compact? (always true for finite spaces)
    pub is_compact: bool,
    /// Separation level achieved.
    pub separation: SeparationLevel,
    /// Number of connected components.
    pub num_components: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TopologyAxiomViolation {
    /// ∅ is not in the family.
    MissingEmpty,
    /// The full set X is not in the family.
    MissingFull,
    /// Some pair of open sets has a union not in the family.
    UnionNotClosed,
    /// Some pair of open sets has an intersection not in the family.
    IntersectionNotClosed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SeparationLevel {
    /// Not even T₀.
    None,
    /// T₀ (Kolmogorov): for every pair, some open set separates them.
    T0,
    /// T₁ (Fréchet): for every pair, each has an open set not containing the other.
    T1,
    /// T₂ (Hausdorff): every pair can be separated by disjoint open sets.
    T2,
}

// ───────────────────────────────────────────────────────────────────
// Axiom verification
// ───────────────────────────────────────────────────────────────────

impl FiniteTopology {
    /// Construct a topology from explicit open sets (bitmasks).
    pub fn new(n: usize, opens: Vec<Vec<bool>>) -> Self {
        Self { n, opens }
    }

    /// Construct the discrete topology on n points (every subset is open).
    pub fn discrete(n: usize) -> Self {
        let mut opens = Vec::new();
        for mask in 0..(1u64 << n) {
            let set: Vec<bool> = (0..n).map(|i| (mask >> i) & 1 == 1).collect();
            opens.push(set);
        }
        Self { n, opens }
    }

    /// Construct the indiscrete topology on n points ({∅, X} only).
    pub fn indiscrete(n: usize) -> Self {
        let empty = vec![false; n];
        let full = vec![true; n];
        Self {
            n,
            opens: vec![empty, full],
        }
    }

    fn contains_set(&self, target: &[bool]) -> bool {
        self.opens.iter().any(|s| s == target)
    }

    /// Verify the three open-set axioms:
    /// 1. ∅ ∈ τ
    /// 2. X ∈ τ
    /// 3. τ is closed under finite intersections and arbitrary unions
    pub fn verify_axioms(&self) -> Vec<TopologyAxiomViolation> {
        let mut violations = Vec::new();

        let empty = vec![false; self.n];
        let full = vec![true; self.n];

        if !self.contains_set(&empty) {
            violations.push(TopologyAxiomViolation::MissingEmpty);
        }
        if !self.contains_set(&full) {
            violations.push(TopologyAxiomViolation::MissingFull);
        }

        // Check closure under pairwise union
        for i in 0..self.opens.len() {
            for j in i..self.opens.len() {
                let union: Vec<bool> = self.opens[i]
                    .iter()
                    .zip(self.opens[j].iter())
                    .map(|(&a, &b)| a || b)
                    .collect();
                if !self.contains_set(&union) {
                    violations.push(TopologyAxiomViolation::UnionNotClosed);
                    // One witness suffices
                    break;
                }
            }
            if violations
                .iter()
                .any(|v| *v == TopologyAxiomViolation::UnionNotClosed)
            {
                break;
            }
        }

        // Check closure under pairwise intersection
        for i in 0..self.opens.len() {
            for j in i..self.opens.len() {
                let inter: Vec<bool> = self.opens[i]
                    .iter()
                    .zip(self.opens[j].iter())
                    .map(|(&a, &b)| a && b)
                    .collect();
                if !self.contains_set(&inter) {
                    violations.push(TopologyAxiomViolation::IntersectionNotClosed);
                    break;
                }
            }
            if violations
                .iter()
                .any(|v| *v == TopologyAxiomViolation::IntersectionNotClosed)
            {
                break;
            }
        }

        violations
    }
}

// ───────────────────────────────────────────────────────────────────
// Topological properties
// ───────────────────────────────────────────────────────────────────

/// Test connectedness: the space is connected iff it cannot be written
/// as a union of two disjoint nonempty open sets.
pub fn is_connected(topo: &FiniteTopology) -> bool {
    for i in 0..topo.opens.len() {
        let u = &topo.opens[i];
        // Skip empty and full
        if u.iter().all(|&x| !x) || u.iter().all(|&x| x) {
            continue;
        }
        // Complement of u
        let complement: Vec<bool> = u.iter().map(|&x| !x).collect();
        if topo.contains_set(&complement) {
            // Both u and its complement are open, and both nonempty → disconnected
            return false;
        }
    }
    true
}

/// Compute connected components via the specialization preorder.
/// Two points are in the same component if they cannot be separated
/// by a clopen set.
pub fn connected_components(topo: &FiniteTopology) -> Vec<Vec<usize>> {
    let n = topo.n;
    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        let mut r = x;
        while parent[r] != r {
            parent[r] = parent[parent[r]];
            r = parent[r];
        }
        r
    }

    fn union(parent: &mut [usize], a: usize, b: usize) {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra != rb {
            parent[ra] = rb;
        }
    }

    // Two points are in the same component if no clopen set separates them.
    // Clopen = both open and complement-open.
    let clopen_sets: Vec<&Vec<bool>> = topo
        .opens
        .iter()
        .filter(|u| {
            let comp: Vec<bool> = u.iter().map(|&x| !x).collect();
            topo.contains_set(&comp)
        })
        .collect();

    // If the only clopen sets are ∅ and X, everything is one component
    for i in 0..n {
        for j in (i + 1)..n {
            // i and j are in the same component if no clopen set separates them
            let separated = clopen_sets.iter().any(|s| s[i] != s[j]);
            if !separated {
                union(&mut parent, i, j);
            }
        }
    }

    let mut components: std::collections::HashMap<usize, Vec<usize>> =
        std::collections::HashMap::new();
    for i in 0..n {
        let root = find(&mut parent, i);
        components.entry(root).or_default().push(i);
    }
    components.into_values().collect()
}

/// Determine the separation level (T₀, T₁, T₂).
pub fn separation_level(topo: &FiniteTopology) -> SeparationLevel {
    let n = topo.n;

    // T₀: for every pair (x, y), there exists an open set containing
    // one but not the other.
    let mut is_t0 = true;
    for i in 0..n {
        for j in (i + 1)..n {
            let separated = topo.opens.iter().any(|u| u[i] != u[j]);
            if !separated {
                is_t0 = false;
                break;
            }
        }
        if !is_t0 {
            break;
        }
    }
    if !is_t0 {
        return SeparationLevel::None;
    }

    // T₁: for every pair (x, y), there exist open sets U ∋ x, y ∉ U
    // and V ∋ y, x ∉ V.
    let mut is_t1 = true;
    for i in 0..n {
        for j in (i + 1)..n {
            let has_u = topo.opens.iter().any(|u| u[i] && !u[j]);
            let has_v = topo.opens.iter().any(|v| v[j] && !v[i]);
            if !has_u || !has_v {
                is_t1 = false;
                break;
            }
        }
        if !is_t1 {
            break;
        }
    }
    if !is_t1 {
        return SeparationLevel::T0;
    }

    // T₂ (Hausdorff): for every pair, disjoint open sets separating them.
    let mut is_t2 = true;
    for i in 0..n {
        for j in (i + 1)..n {
            let has_disjoint = topo.opens.iter().any(|u| {
                u[i] && !u[j]
                    && topo
                        .opens
                        .iter()
                        .any(|v| v[j] && !v[i] && u.iter().zip(v.iter()).all(|(&a, &b)| !(a && b)))
            });
            if !has_disjoint {
                is_t2 = false;
                break;
            }
        }
        if !is_t2 {
            break;
        }
    }

    if is_t2 {
        SeparationLevel::T2
    } else {
        SeparationLevel::T1
    }
}

/// Full topological classification.
pub fn classify_topology(topo: &FiniteTopology) -> TopologyDiagnostic {
    let violated_axioms = topo.verify_axioms();
    let is_valid = violated_axioms.is_empty();
    let components = connected_components(topo);

    TopologyDiagnostic {
        is_valid_topology: is_valid,
        violated_axioms,
        is_connected: components.len() == 1,
        is_compact: true, // finite spaces are always compact
        separation: if is_valid {
            separation_level(topo)
        } else {
            SeparationLevel::None
        },
        num_components: components.len(),
    }
}

// ───────────────────────────────────────────────────────────────────
// Lambda trait impl
// ───────────────────────────────────────────────────────────────────

pub struct PointSetTopologyLambda;

impl super::LambdaOp for PointSetTopologyLambda {
    fn name(&self) -> &'static str {
        "lambda_point_set_topology"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let topo = parse_topology(text)?;
        let diag = classify_topology(&topo);
        Ok(NemotronValue::Text(format!(
            "valid={}, connected={}, compact={}, separation={:?}, components={}",
            diag.is_valid_topology,
            diag.is_connected,
            diag.is_compact,
            diag.separation,
            diag.num_components,
        )))
    }
}

/// Parse topology from text format:
/// ```text
/// n=3
/// {0,1}
/// {1,2}
/// {0,1,2}
/// {}
/// ```
fn parse_topology(text: &str) -> Result<FiniteTopology, LambdaFailure> {
    let lines: Vec<&str> = text
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty())
        .collect();
    if lines.is_empty() {
        return Err(LambdaFailure::UndefinedTransformation);
    }

    // First line: n=<number>
    let n: usize = lines[0]
        .strip_prefix("n=")
        .and_then(|s| s.trim().parse().ok())
        .ok_or(LambdaFailure::UndefinedTransformation)?;

    if n == 0 || n > 20 {
        return Err(LambdaFailure::UndefinedTransformation);
    }

    let mut opens = Vec::new();
    for line in &lines[1..] {
        let trimmed = line.trim_matches(|c| c == '{' || c == '}');
        let mut set = vec![false; n];
        if !trimmed.is_empty() {
            for idx_str in trimmed.split(',') {
                let idx: usize = idx_str
                    .trim()
                    .parse()
                    .map_err(|_| LambdaFailure::UndefinedTransformation)?;
                if idx >= n {
                    return Err(LambdaFailure::UndefinedTransformation);
                }
                set[idx] = true;
            }
        }
        opens.push(set);
    }

    Ok(FiniteTopology::new(n, opens))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn discrete_topology_is_valid_and_hausdorff() {
        let topo = FiniteTopology::discrete(3);
        let diag = classify_topology(&topo);
        assert!(diag.is_valid_topology);
        assert!(!diag.is_connected);
        assert!(diag.is_compact);
        assert_eq!(diag.separation, SeparationLevel::T2);
    }

    #[test]
    fn indiscrete_topology_is_valid_and_connected() {
        let topo = FiniteTopology::indiscrete(3);
        let diag = classify_topology(&topo);
        assert!(diag.is_valid_topology);
        assert!(diag.is_connected);
        // Indiscrete on >1 points: no separation
        assert_eq!(diag.separation, SeparationLevel::None);
    }

    #[test]
    fn missing_empty_set_violates_axiom() {
        let topo = FiniteTopology::new(2, vec![vec![true, true]]);
        let violations = topo.verify_axioms();
        assert!(violations.contains(&TopologyAxiomViolation::MissingEmpty));
    }

    #[test]
    fn disconnected_space_detected() {
        // {0,1} with opens: ∅, {0}, {1}, {0,1}
        let topo = FiniteTopology::new(
            2,
            vec![
                vec![false, false],
                vec![true, false],
                vec![false, true],
                vec![true, true],
            ],
        );
        let diag = classify_topology(&topo);
        assert!(diag.is_valid_topology);
        assert!(!diag.is_connected);
        assert_eq!(diag.num_components, 2);
    }

    #[test]
    fn sierpinski_space_is_t0_not_t1() {
        // Sierpiński space: X = {0, 1}, τ = {∅, {0}, {0,1}}
        let topo = FiniteTopology::new(
            2,
            vec![vec![false, false], vec![true, false], vec![true, true]],
        );
        let diag = classify_topology(&topo);
        assert!(diag.is_valid_topology);
        assert!(diag.is_connected);
        assert_eq!(diag.separation, SeparationLevel::T0);
    }

    #[test]
    fn apply_via_trait() {
        let op = PointSetTopologyLambda;
        let input = NemotronValue::Text("n=2\n{}\n{0}\n{0,1}".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("valid=true"));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for PointSetTopologyLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for PointSetTopologyLambda {
    fn name(&self) -> &'static str {
        "lambda_point_set_topology"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for PointSetTopologyLambda {}
