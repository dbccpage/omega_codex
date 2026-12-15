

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
