// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l043__axiological_manifolds.rs bytes=17759 sha256=954d5b72ebb6a1a36bcc54d85d6b3535b6852ef9f3e12988786a6a8d7205f08e
//! --- yaml
//! title: axiological_manifolds
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Topos Theory / Convex Geometry / Game Theory
//! substrate: Rust
//! ---
//! # L043 — Axiological Manifolds (Formal Ethics)
//!
//! **Core thesis:** Morality and utility are not subjective philosophies;
//! they are boundary conditions on a Pareto-optimal manifold.
//!
//! 1. Utilitarian vs. Deontological Ethics as Metric Norms:
//!    - Utilitarianism: maximize scalar sum → l2-norm (aggregate welfare).
//!    - Deontology: enforce strict constraints on individual rights → l∞-norm
//!      (no individual may be violated).
//!
//! 2. Pareto Efficiency as Convex Hull Boundary:
//!    Movement off the Pareto frontier mathematically forces a structural
//!    deficit D > 0 (someone is made worse off).
//!
//! 3. Nash Bargaining Solution as a Fixed Geometric Point:
//!    The unique point maximizing the product of surplus utilities,
//!    located via Lagrange multipliers on the Pareto boundary.
//!
//! Tower bridges:
//!   down → l043::module (R-module structure of value vectors)
//!   across → l033::game_theoretic_sheaves (strategic interaction)
//!   up → l034::semantic_manifolds (meaning-space geometry)

// ---------------------------------------------------------------------------
// 1. Value Vectors and Ethical Norms
// ---------------------------------------------------------------------------

/// A value vector: each component represents one stakeholder's utility.
#[derive(Debug, Clone, PartialEq)]
pub struct ValueVector {
    pub utilities: Vec<f64>,
}

impl ValueVector {
    pub fn new(utilities: Vec<f64>) -> Self {
        Self { utilities }
    }

    pub fn dim(&self) -> usize {
        self.utilities.len()
    }

    /// L1 norm: sum of absolute utilities (total absolute welfare).
    pub fn l1_norm(&self) -> f64 {
        self.utilities.iter().map(|u| u.abs()).sum()
    }

    /// L2 norm: Euclidean aggregate welfare (utilitarian metric).
    pub fn l2_norm(&self) -> f64 {
        self.utilities.iter().map(|u| u * u).sum::<f64>().sqrt()
    }

    /// L∞ norm: maximum individual utility magnitude (deontological metric).
    /// Under deontological ethics, no individual component may exceed bounds.
    pub fn linf_norm(&self) -> f64 {
        self.utilities
            .iter()
            .map(|u| u.abs())
            .fold(0.0_f64, f64::max)
    }

    /// Utilitarian score: the sum of all utilities (aggregate welfare).
    pub fn utilitarian_score(&self) -> f64 {
        self.utilities.iter().sum()
    }

    /// Deontological compliance: check that no individual utility
    /// falls below the given minimum threshold (rights floor).
    pub fn deontological_compliance(&self, min_threshold: f64) -> bool {
        self.utilities.iter().all(|&u| u >= min_threshold)
    }

    /// Structural deficit: the l1-norm of the negative components.
    /// D > 0 means at least one stakeholder is harmed.
    pub fn structural_deficit(&self) -> f64 {
        self.utilities
            .iter()
            .filter(|&&u| u < 0.0)
            .map(|u| u.abs())
            .sum()
    }
}

// ---------------------------------------------------------------------------
// 2. Ethical Framework Comparison
// ---------------------------------------------------------------------------

/// An ethical framework encoded as a norm + constraint system.
#[derive(Debug, Clone, PartialEq)]
pub enum EthicalFramework {
    /// Maximize total welfare (sum of utilities).
    Utilitarian,
    /// Ensure no individual right is violated (min utility ≥ threshold).
    Deontological { rights_floor: f64 },
    /// Maximize the minimum utility (Rawlsian maximin).
    Rawlsian,
}

/// Result of evaluating an outcome under an ethical framework.
#[derive(Debug, Clone)]
pub struct EthicalEvaluation {
    pub framework: String,
    pub score: f64,
    pub compliant: bool,
    pub deficit: f64,
}

/// Evaluate a value vector under a given ethical framework.
pub fn evaluate(v: &ValueVector, framework: &EthicalFramework) -> EthicalEvaluation {
    match framework {
        EthicalFramework::Utilitarian => {
            let score = v.utilitarian_score();
            EthicalEvaluation {
                framework: "Utilitarian".to_string(),
                score,
                compliant: score >= 0.0,
                deficit: v.structural_deficit(),
            }
        }
        EthicalFramework::Deontological { rights_floor } => {
            let compliant = v.deontological_compliance(*rights_floor);
            let min_val = v.utilities.iter().copied().fold(f64::INFINITY, f64::min);
            let deficit = if min_val < *rights_floor {
                rights_floor - min_val
            } else {
                0.0
            };
            EthicalEvaluation {
                framework: "Deontological".to_string(),
                score: min_val,
                compliant,
                deficit,
            }
        }
        EthicalFramework::Rawlsian => {
            let min_val = v.utilities.iter().copied().fold(f64::INFINITY, f64::min);
            EthicalEvaluation {
                framework: "Rawlsian".to_string(),
                score: min_val,
                compliant: min_val >= 0.0,
                deficit: if min_val < 0.0 { -min_val } else { 0.0 },
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Pareto Efficiency — Convex Hull Boundary
// ---------------------------------------------------------------------------

/// Result of Pareto analysis.
#[derive(Debug, Clone)]
pub struct ParetoAnalysis {
    /// Indices of Pareto-optimal outcomes.
    pub pareto_frontier: Vec<usize>,
    /// Indices of dominated outcomes.
    pub dominated: Vec<usize>,
    /// For each dominated point, the structural deficit D from the nearest
    /// Pareto-optimal point.
    pub deficits: Vec<(usize, f64)>,
}

/// Check if outcome `a` Pareto-dominates outcome `b`:
/// a_i ≥ b_i for all i, and a_j > b_j for at least one j.
pub fn pareto_dominates(a: &ValueVector, b: &ValueVector) -> bool {
    if a.dim() != b.dim() || a.dim() == 0 {
        return false;
    }
    let mut at_least_one_strict = false;
    for (ai, bi) in a.utilities.iter().zip(b.utilities.iter()) {
        if ai < bi {
            return false;
        }
        if ai > bi {
            at_least_one_strict = true;
        }
    }
    at_least_one_strict
}

/// Compute the Pareto frontier from a set of outcomes.
/// Returns indices of non-dominated outcomes.
pub fn pareto_frontier(outcomes: &[ValueVector]) -> ParetoAnalysis {
    let n = outcomes.len();
    let mut is_dominated = vec![false; n];

    for i in 0..n {
        if is_dominated[i] {
            continue;
        }
        for j in 0..n {
            if i == j || is_dominated[j] {
                continue;
            }
            if pareto_dominates(&outcomes[j], &outcomes[i]) {
                is_dominated[i] = true;
                break;
            }
        }
    }

    let pareto: Vec<usize> = (0..n).filter(|&i| !is_dominated[i]).collect();
    let dominated: Vec<usize> = (0..n).filter(|&i| is_dominated[i]).collect();

    // Compute structural deficit for each dominated point:
    // D = min over Pareto points of l1-distance.
    let deficits: Vec<(usize, f64)> = dominated
        .iter()
        .map(|&d_idx| {
            let min_dist = pareto
                .iter()
                .map(|&p_idx| {
                    outcomes[d_idx]
                        .utilities
                        .iter()
                        .zip(outcomes[p_idx].utilities.iter())
                        .map(|(a, b)| (a - b).abs())
                        .sum::<f64>()
                })
                .fold(f64::INFINITY, f64::min);
            (d_idx, min_dist)
        })
        .collect();

    ParetoAnalysis {
        pareto_frontier: pareto,
        dominated,
        deficits,
    }
}

// ---------------------------------------------------------------------------
// 4. Nash Bargaining Solution — Fixed Geometric Point
// ---------------------------------------------------------------------------

/// The Nash Bargaining Solution (NBS) result.
#[derive(Debug, Clone)]
pub struct NashBargainingSolution {
    /// The optimal allocation vector.
    pub allocation: Vec<f64>,
    /// The Nash product: Π(u_i - d_i) at the solution.
    pub nash_product: f64,
    /// The disagreement point.
    pub disagreement: Vec<f64>,
}

/// Compute the Nash Bargaining Solution on the Pareto frontier.
///
/// The NBS is the unique point on the feasible set boundary that maximizes
/// the Nash product Π(u_i - d_i), where d is the disagreement point.
///
/// For the linear feasible set {x : Σx_i ≤ S, x_i ≥ d_i}, the NBS
/// is given by equal surplus sharing: x_i = d_i + (S - Σd_i) / n.
///
/// In the general case, we search over the provided Pareto frontier points.
pub fn nash_bargaining(
    frontier: &[ValueVector],
    disagreement: &[f64],
) -> Option<NashBargainingSolution> {
    if frontier.is_empty() || disagreement.is_empty() {
        return None;
    }

    let n = disagreement.len();
    let mut best_product = f64::NEG_INFINITY;
    let mut best_allocation: Option<Vec<f64>> = None;

    for outcome in frontier {
        if outcome.dim() != n {
            continue;
        }
        // Check feasibility: all utilities ≥ disagreement utilities.
        let feasible = outcome
            .utilities
            .iter()
            .zip(disagreement.iter())
            .all(|(u, d)| *u >= *d);
        if !feasible {
            continue;
        }

        // Nash product: Π(u_i - d_i)
        let product: f64 = outcome
            .utilities
            .iter()
            .zip(disagreement.iter())
            .map(|(u, d)| (u - d).max(0.0))
            .product();

        if product > best_product {
            best_product = product;
            best_allocation = Some(outcome.utilities.clone());
        }
    }

    best_allocation.map(|alloc| NashBargainingSolution {
        allocation: alloc,
        nash_product: best_product,
        disagreement: disagreement.to_vec(),
    })
}

/// Compute the analytical Nash Bargaining Solution for a linear feasible set.
/// Given total surplus S and disagreement point d, the NBS is:
///   x_i = d_i + (S - Σd_i) / n
pub fn nash_bargaining_linear(
    total_surplus: f64,
    disagreement: &[f64],
) -> Option<NashBargainingSolution> {
    if disagreement.is_empty() {
        return None;
    }
    let n = disagreement.len() as f64;
    let d_sum: f64 = disagreement.iter().sum();
    if total_surplus < d_sum {
        return None; // Infeasible.
    }
    let equal_share = (total_surplus - d_sum) / n;
    let allocation: Vec<f64> = disagreement.iter().map(|d| d + equal_share).collect();
    let nash_product: f64 = allocation
        .iter()
        .zip(disagreement.iter())
        .map(|(u, d)| (u - d).max(0.0))
        .product();

    Some(NashBargainingSolution {
        allocation,
        nash_product,
        disagreement: disagreement.to_vec(),
    })
}

// ---------------------------------------------------------------------------
// 5. Moral Topology — Cohomological Obstruction to Ethical Consensus
// ---------------------------------------------------------------------------

/// Compute the ethical defect of moving from one value state to another.
/// If defect > 0, the transition violates at least one stakeholder's rights.
pub fn ethical_transition_defect(from: &ValueVector, to: &ValueVector) -> f64 {
    if from.dim() != to.dim() {
        return f64::INFINITY;
    }
    // The defect is the l1-norm of the negative part of (to - from):
    // any component where utility decreases constitutes a harm.
    from.utilities
        .iter()
        .zip(to.utilities.iter())
        .map(|(f, t)| if t < f { f - t } else { 0.0 })
        .sum()
}

/// Check if a sequence of transitions forms a Pareto improvement path:
/// every step must not decrease any stakeholder's utility.
pub fn is_pareto_improvement_path(path: &[ValueVector]) -> bool {
    for window in path.windows(2) {
        let defect = ethical_transition_defect(&window[0], &window[1]);
        if defect > 1e-12 {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_utilitarian_score() {
        let v = ValueVector::new(vec![3.0, 5.0, -1.0]);
        assert!((v.utilitarian_score() - 7.0).abs() < 1e-10);
        assert!(!v.deontological_compliance(0.0)); // -1.0 < 0.0
    }

    #[test]
    fn test_deontological_compliance() {
        let v = ValueVector::new(vec![2.0, 3.0, 1.0]);
        assert!(v.deontological_compliance(1.0));
        assert!(!v.deontological_compliance(1.5));
    }

    #[test]
    fn test_norms() {
        let v = ValueVector::new(vec![3.0, -4.0]);
        assert!((v.l1_norm() - 7.0).abs() < 1e-10);
        assert!((v.l2_norm() - 5.0).abs() < 1e-10);
        assert!((v.linf_norm() - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_structural_deficit() {
        let v = ValueVector::new(vec![3.0, -2.0, 5.0, -1.0]);
        assert!((v.structural_deficit() - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_pareto_dominance() {
        let a = ValueVector::new(vec![3.0, 5.0]);
        let b = ValueVector::new(vec![2.0, 4.0]);
        let c = ValueVector::new(vec![4.0, 3.0]);
        assert!(pareto_dominates(&a, &b)); // a dominates b
        assert!(!pareto_dominates(&a, &c)); // a does not dominate c
        assert!(!pareto_dominates(&b, &a)); // b does not dominate a
    }

    #[test]
    fn test_pareto_frontier() {
        let outcomes = vec![
            ValueVector::new(vec![5.0, 1.0]), // Pareto-optimal
            ValueVector::new(vec![1.0, 5.0]), // Pareto-optimal
            ValueVector::new(vec![3.0, 3.0]), // Pareto-optimal
            ValueVector::new(vec![2.0, 2.0]), // Dominated by (3,3)
        ];
        let analysis = pareto_frontier(&outcomes);
        assert_eq!(analysis.pareto_frontier.len(), 3);
        assert_eq!(analysis.dominated, vec![3]);
        assert!(!analysis.deficits.is_empty());
    }

    #[test]
    fn test_nash_bargaining_linear() {
        // 3 players, disagreement (0,0,0), surplus 9 → each gets 3.
        let result = nash_bargaining_linear(9.0, &[0.0, 0.0, 0.0]).unwrap();
        assert!((result.allocation[0] - 3.0).abs() < 1e-10);
        assert!((result.allocation[1] - 3.0).abs() < 1e-10);
        assert!((result.allocation[2] - 3.0).abs() < 1e-10);
        // Nash product = 3^3 = 27
        assert!((result.nash_product - 27.0).abs() < 1e-10);
    }

    #[test]
    fn test_nash_bargaining_asymmetric() {
        // Disagreement (1, 2), surplus 10 → each gets d + (10-3)/2 = d + 3.5.
        let result = nash_bargaining_linear(10.0, &[1.0, 2.0]).unwrap();
        assert!((result.allocation[0] - 4.5).abs() < 1e-10);
        assert!((result.allocation[1] - 5.5).abs() < 1e-10);
    }

    #[test]
    fn test_ethical_framework_evaluation() {
        let v = ValueVector::new(vec![5.0, -1.0, 3.0]);

        let util_eval = evaluate(&v, &EthicalFramework::Utilitarian);
        assert!((util_eval.score - 7.0).abs() < 1e-10);
        assert!(util_eval.compliant);

        let deont_eval = evaluate(&v, &EthicalFramework::Deontological { rights_floor: 0.0 });
        assert!(!deont_eval.compliant); // -1.0 < 0.0
        assert!((deont_eval.deficit - 1.0).abs() < 1e-10);

        let rawls_eval = evaluate(&v, &EthicalFramework::Rawlsian);
        assert!((rawls_eval.score - (-1.0)).abs() < 1e-10);
        assert!(!rawls_eval.compliant);
    }

    #[test]
    fn test_ethical_transition_defect() {
        let from = ValueVector::new(vec![3.0, 5.0]);
        let to = ValueVector::new(vec![4.0, 3.0]); // Stakeholder 2 loses 2.
        let defect = ethical_transition_defect(&from, &to);
        assert!((defect - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_pareto_improvement_path() {
        let path = vec![
            ValueVector::new(vec![1.0, 1.0]),
            ValueVector::new(vec![2.0, 2.0]),
            ValueVector::new(vec![3.0, 3.0]),
        ];
        assert!(is_pareto_improvement_path(&path));

        let bad_path = vec![
            ValueVector::new(vec![1.0, 1.0]),
            ValueVector::new(vec![3.0, 0.5]), // stakeholder 2 loses
        ];
        assert!(!is_pareto_improvement_path(&bad_path));
    }

    #[test]
    fn test_nash_bargaining_frontier() {
        let frontier = vec![
            ValueVector::new(vec![5.0, 1.0]),
            ValueVector::new(vec![3.0, 3.0]),
            ValueVector::new(vec![1.0, 5.0]),
        ];
        let disagreement = vec![0.0, 0.0];
        let result = nash_bargaining(&frontier, &disagreement).unwrap();
        // (3,3) gives product 9; (5,1) gives 5; (1,5) gives 5.
        assert!((result.nash_product - 9.0).abs() < 1e-10);
        assert_eq!(result.allocation, vec![3.0, 3.0]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l043__axiological_manifolds.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__axiological_manifolds.rs bytes=12003 sha256=7b2dfa2690a8053e3066be7c0cb30f11ee47dda94665e5867ceb88dd04c71ff3


#[derive(Debug, Clone, PartialEq)]
pub struct ValueVector {
    pub utilities: Vec<f64>,
}

impl ValueVector {
    pub fn new(utilities: Vec<f64>) -> Self {
        Self { utilities }
    }

    pub fn dim(&self) -> usize {
        self.utilities.len()
    }

    pub fn l1_norm(&self) -> f64 {
        self.utilities.iter().map(|u| u.abs()).sum()
    }

    pub fn l2_norm(&self) -> f64 {
        self.utilities.iter().map(|u| u * u).sum::<f64>().sqrt()
    }

    pub fn linf_norm(&self) -> f64 {
        self.utilities
            .iter()
            .map(|u| u.abs())
            .fold(0.0_f64, f64::max)
    }

    pub fn utilitarian_score(&self) -> f64 {
        self.utilities.iter().sum()
    }

    pub fn deontological_compliance(&self, min_threshold: f64) -> bool {
        self.utilities.iter().all(|&u| u >= min_threshold)
    }

    pub fn structural_deficit(&self) -> f64 {
        self.utilities
            .iter()
            .filter(|&&u| u < 0.0)
            .map(|u| u.abs())
            .sum()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum EthicalFramework {
    Utilitarian,
    Deontological { rights_floor: f64 },
    Rawlsian,
}

#[derive(Debug, Clone)]
pub struct EthicalEvaluation {
    pub framework: String,
    pub score: f64,
    pub compliant: bool,
    pub deficit: f64,
}

pub fn evaluate(v: &ValueVector, framework: &EthicalFramework) -> EthicalEvaluation {
    match framework {
        EthicalFramework::Utilitarian => {
            let score = v.utilitarian_score();
            EthicalEvaluation {
                framework: "Utilitarian".to_string(),
                score,
                compliant: score >= 0.0,
                deficit: v.structural_deficit(),
            }
        }
        EthicalFramework::Deontological { rights_floor } => {
            let compliant = v.deontological_compliance(*rights_floor);
            let min_val = v.utilities.iter().copied().fold(f64::INFINITY, f64::min);
            let deficit = if min_val < *rights_floor {
                rights_floor - min_val
            } else {
                0.0
            };
            EthicalEvaluation {
                framework: "Deontological".to_string(),
                score: min_val,
                compliant,
                deficit,
            }
        }
        EthicalFramework::Rawlsian => {
            let min_val = v.utilities.iter().copied().fold(f64::INFINITY, f64::min);
            EthicalEvaluation {
                framework: "Rawlsian".to_string(),
                score: min_val,
                compliant: min_val >= 0.0,
                deficit: if min_val < 0.0 { -min_val } else { 0.0 },
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct ParetoAnalysis {
    pub pareto_frontier: Vec<usize>,
    pub dominated: Vec<usize>,
    pub deficits: Vec<(usize, f64)>,
}

pub fn pareto_dominates(a: &ValueVector, b: &ValueVector) -> bool {
    if a.dim() != b.dim() || a.dim() == 0 {
        return false;
    }
    let mut at_least_one_strict = false;
    for (ai, bi) in a.utilities.iter().zip(b.utilities.iter()) {
        if ai < bi {
            return false;
        }
        if ai > bi {
            at_least_one_strict = true;
        }
    }
    at_least_one_strict
}

pub fn pareto_frontier(outcomes: &[ValueVector]) -> ParetoAnalysis {
    let n = outcomes.len();
    let mut is_dominated = vec![false; n];

    for i in 0..n {
        if is_dominated[i] {
            continue;
        }
        for j in 0..n {
            if i == j || is_dominated[j] {
                continue;
            }
            if pareto_dominates(&outcomes[j], &outcomes[i]) {
                is_dominated[i] = true;
                break;
            }
        }
    }

    let pareto: Vec<usize> = (0..n).filter(|&i| !is_dominated[i]).collect();
    let dominated: Vec<usize> = (0..n).filter(|&i| is_dominated[i]).collect();

    let deficits: Vec<(usize, f64)> = dominated
        .iter()
        .map(|&d_idx| {
            let min_dist = pareto
                .iter()
                .map(|&p_idx| {
                    outcomes[d_idx]
                        .utilities
                        .iter()
                        .zip(outcomes[p_idx].utilities.iter())
                        .map(|(a, b)| (a - b).abs())
                        .sum::<f64>()
                })
                .fold(f64::INFINITY, f64::min);
            (d_idx, min_dist)
        })
        .collect();

    ParetoAnalysis {
        pareto_frontier: pareto,
        dominated,
        deficits,
    }
}

#[derive(Debug, Clone)]
pub struct NashBargainingSolution {
    pub allocation: Vec<f64>,
    pub nash_product: f64,
    pub disagreement: Vec<f64>,
}

pub fn nash_bargaining(
    frontier: &[ValueVector],
    disagreement: &[f64],
) -> Option<NashBargainingSolution> {
    if frontier.is_empty() || disagreement.is_empty() {
        return None;
    }

    let n = disagreement.len();
    let mut best_product = f64::NEG_INFINITY;
    let mut best_allocation: Option<Vec<f64>> = None;

    for outcome in frontier {
        if outcome.dim() != n {
            continue;
        }
        let feasible = outcome
            .utilities
            .iter()
            .zip(disagreement.iter())
            .all(|(u, d)| *u >= *d);
        if !feasible {
            continue;
        }

        let product: f64 = outcome
            .utilities
            .iter()
            .zip(disagreement.iter())
            .map(|(u, d)| (u - d).max(0.0))
            .product();

        if product > best_product {
            best_product = product;
            best_allocation = Some(outcome.utilities.clone());
        }
    }

    best_allocation.map(|alloc| NashBargainingSolution {
        allocation: alloc,
        nash_product: best_product,
        disagreement: disagreement.to_vec(),
    })
}

pub fn nash_bargaining_linear(
    total_surplus: f64,
    disagreement: &[f64],
) -> Option<NashBargainingSolution> {
    if disagreement.is_empty() {
        return None;
    }
    let n = disagreement.len() as f64;
    let d_sum: f64 = disagreement.iter().sum();
    if total_surplus < d_sum {
        return None; // Infeasible.
    }
    let equal_share = (total_surplus - d_sum) / n;
    let allocation: Vec<f64> = disagreement.iter().map(|d| d + equal_share).collect();
    let nash_product: f64 = allocation
        .iter()
        .zip(disagreement.iter())
        .map(|(u, d)| (u - d).max(0.0))
        .product();

    Some(NashBargainingSolution {
        allocation,
        nash_product,
        disagreement: disagreement.to_vec(),
    })
}

pub fn ethical_transition_defect(from: &ValueVector, to: &ValueVector) -> f64 {
    if from.dim() != to.dim() {
        return f64::INFINITY;
    }
    from.utilities
        .iter()
        .zip(to.utilities.iter())
        .map(|(f, t)| if t < f { f - t } else { 0.0 })
        .sum()
}

pub fn is_pareto_improvement_path(path: &[ValueVector]) -> bool {
    for window in path.windows(2) {
        let defect = ethical_transition_defect(&window[0], &window[1]);
        if defect > 1e-12 {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_utilitarian_score() {
        let v = ValueVector::new(vec![3.0, 5.0, -1.0]);
        assert!((v.utilitarian_score() - 7.0).abs() < 1e-10);
        assert!(!v.deontological_compliance(0.0)); // -1.0 < 0.0
    }

    #[test]
    fn test_deontological_compliance() {
        let v = ValueVector::new(vec![2.0, 3.0, 1.0]);
        assert!(v.deontological_compliance(1.0));
        assert!(!v.deontological_compliance(1.5));
    }

    #[test]
    fn test_norms() {
        let v = ValueVector::new(vec![3.0, -4.0]);
        assert!((v.l1_norm() - 7.0).abs() < 1e-10);
        assert!((v.l2_norm() - 5.0).abs() < 1e-10);
        assert!((v.linf_norm() - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_structural_deficit() {
        let v = ValueVector::new(vec![3.0, -2.0, 5.0, -1.0]);
        assert!((v.structural_deficit() - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_pareto_dominance() {
        let a = ValueVector::new(vec![3.0, 5.0]);
        let b = ValueVector::new(vec![2.0, 4.0]);
        let c = ValueVector::new(vec![4.0, 3.0]);
        assert!(pareto_dominates(&a, &b)); // a dominates b
        assert!(!pareto_dominates(&a, &c)); // a does not dominate c
        assert!(!pareto_dominates(&b, &a)); // b does not dominate a
    }

    #[test]
    fn test_pareto_frontier() {
        let outcomes = vec![
            ValueVector::new(vec![5.0, 1.0]), // Pareto-optimal
            ValueVector::new(vec![1.0, 5.0]), // Pareto-optimal
            ValueVector::new(vec![3.0, 3.0]), // Pareto-optimal
            ValueVector::new(vec![2.0, 2.0]), // Dominated by (3,3)
        ];
        let analysis = pareto_frontier(&outcomes);
        assert_eq!(analysis.pareto_frontier.len(), 3);
        assert_eq!(analysis.dominated, vec![3]);
        assert!(!analysis.deficits.is_empty());
    }

    #[test]
    fn test_nash_bargaining_linear() {
        let result = nash_bargaining_linear(9.0, &[0.0, 0.0, 0.0]).unwrap();
        assert!((result.allocation[0] - 3.0).abs() < 1e-10);
        assert!((result.allocation[1] - 3.0).abs() < 1e-10);
        assert!((result.allocation[2] - 3.0).abs() < 1e-10);
        assert!((result.nash_product - 27.0).abs() < 1e-10);
    }

    #[test]
    fn test_nash_bargaining_asymmetric() {
        let result = nash_bargaining_linear(10.0, &[1.0, 2.0]).unwrap();
        assert!((result.allocation[0] - 4.5).abs() < 1e-10);
        assert!((result.allocation[1] - 5.5).abs() < 1e-10);
    }

    #[test]
    fn test_ethical_framework_evaluation() {
        let v = ValueVector::new(vec![5.0, -1.0, 3.0]);

        let util_eval = evaluate(&v, &EthicalFramework::Utilitarian);
        assert!((util_eval.score - 7.0).abs() < 1e-10);
        assert!(util_eval.compliant);

        let deont_eval = evaluate(&v, &EthicalFramework::Deontological { rights_floor: 0.0 });
        assert!(!deont_eval.compliant); // -1.0 < 0.0
        assert!((deont_eval.deficit - 1.0).abs() < 1e-10);

        let rawls_eval = evaluate(&v, &EthicalFramework::Rawlsian);
        assert!((rawls_eval.score - (-1.0)).abs() < 1e-10);
        assert!(!rawls_eval.compliant);
    }

    #[test]
    fn test_ethical_transition_defect() {
        let from = ValueVector::new(vec![3.0, 5.0]);
        let to = ValueVector::new(vec![4.0, 3.0]); // Stakeholder 2 loses 2.
        let defect = ethical_transition_defect(&from, &to);
        assert!((defect - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_pareto_improvement_path() {
        let path = vec![
            ValueVector::new(vec![1.0, 1.0]),
            ValueVector::new(vec![2.0, 2.0]),
            ValueVector::new(vec![3.0, 3.0]),
        ];
        assert!(is_pareto_improvement_path(&path));

        let bad_path = vec![
            ValueVector::new(vec![1.0, 1.0]),
            ValueVector::new(vec![3.0, 0.5]), // stakeholder 2 loses
        ];
        assert!(!is_pareto_improvement_path(&bad_path));
    }

    #[test]
    fn test_nash_bargaining_frontier() {
        let frontier = vec![
            ValueVector::new(vec![5.0, 1.0]),
            ValueVector::new(vec![3.0, 3.0]),
            ValueVector::new(vec![1.0, 5.0]),
        ];
        let disagreement = vec![0.0, 0.0];
        let result = nash_bargaining(&frontier, &disagreement).unwrap();
        assert!((result.nash_product - 9.0).abs() < 1e-10);
        assert_eq!(result.allocation, vec![3.0, 3.0]);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__axiological_manifolds.rs
