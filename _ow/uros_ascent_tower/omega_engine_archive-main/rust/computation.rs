// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__computation.rs bytes=16592 sha256=b51a34585af023aa2b5861c32b7b6b503d722b72245eb316d6471798b34ff1d0
//! Computation theory: Cook-Levin, PH, QBF, minimax, Shor, constructor theory
//!
//! P-IV-025: Cook-Levin Theorem
//! P-IV-027: Polynomial Hierarchy
//! P-IV-028: PSPACE and QBF
//! P-IV-030: Martin-Lof Randomness
//! P-IV-036: Church-Turing-Deutsch Principle
//! P-IV-043: Von Neumann Minimax Theorem
//! P-IV-046: Universal Approximation Theorem
//! P-IV-096: Shor's Algorithm
//! P-IV-097: Constructor Theory

use std::f64::consts::PI;

/// Cook-Levin tableau construction.
#[derive(Debug, Clone)]
pub struct TableauEncoding {
    pub n_variables: usize,
    pub n_clauses: usize,
    pub cell_variables: &'static str,
    pub transition_clauses: &'static str,
    pub initial_clauses: &'static str,
    pub accept_clause: &'static str,
    pub total_formula_size: &'static str,
}

/// Polynomial hierarchy level.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PHLevel {
    pub k: usize,
    pub sigma_k: &'static str,
    pub pi_k: &'static str,
    pub delta_k: &'static str,
    pub complete_problem: &'static str,
}

/// QBF evaluation result.
#[derive(Debug, Clone)]
pub struct QBFResult {
    pub formula_description: String,
    pub is_true: bool,
    pub space_used: usize,
}

/// Minimax game solution.
#[derive(Debug, Clone)]
pub struct MinimaxSolution {
    pub payoff_matrix: [[f64; 2]; 2],
    pub value: f64,
    pub row_strategy: [f64; 2],
    pub col_strategy: [f64; 2],
}

/// Shor's algorithm structure.
#[derive(Debug, Clone)]
pub struct ShorAnalysis {
    pub n_to_factor: u64,
    pub random_base: u64,
    pub period: Option<u64>,
    pub factor_1: Option<u64>,
    pub factor_2: Option<u64>,
    pub qft_register_size: u64,
}

/// Constructor theory task.
#[derive(Debug, Clone)]
pub struct ConstructorTask {
    pub name: &'static str,
    pub input_state: &'static str,
    pub output_state: &'static str,
    pub is_possible: bool,
    pub reason: &'static str,
}

// ============================================================================
// P-IV-025: Cook-Levin Theorem
// ============================================================================

/// Outline of the Cook-Levin reduction: NTM computation -> SAT formula.
pub fn cook_levin_tableau(time_bound: usize, tape_size: usize) -> TableauEncoding {
    // Variables: x_{i,j,s} = "cell (i,j) of tableau contains symbol s"
    let cells = time_bound * tape_size;
    TableauEncoding {
        n_variables: cells * 3, // approx: 3 symbols per cell
        n_clauses: cells * 10,  // approx: window clauses + init + accept
        cell_variables: "x_{i,j,s}: row i, column j, symbol s",
        transition_clauses: "For each 2x3 window: consistent with exists transition of M",
        initial_clauses: "Row 0 encodes initial configuration (input on tape)",
        accept_clause: "exists row i, column j: x_{i,j,q_accept} = true",
        total_formula_size: "O(t(n)^2 . |Gamma|^2) -- polynomial in input size",
    }
}

// ============================================================================
// P-IV-027: Polynomial Hierarchy
// ============================================================================

pub fn polynomial_hierarchy() -> Vec<PHLevel> {
    vec![
        PHLevel {
            k: 0,
            sigma_k: "Sigma_0^P = P",
            pi_k: "Pi_0^P = P",
            delta_k: "Delta_0^P = P",
            complete_problem: "CIRCUIT-VALUE",
        },
        PHLevel {
            k: 1,
            sigma_k: "Sigma_1^P = NP",
            pi_k: "Pi_1^P = coNP",
            delta_k: "Delta_1^P = P",
            complete_problem: "SAT (Sigma_1), TAUTOLOGY (Pi_1)",
        },
        PHLevel {
            k: 2,
            sigma_k: "Sigma_2^P = NP^NP",
            pi_k: "Pi_2^P = coNP^NP",
            delta_k: "Delta_2^P = P^NP",
            complete_problem: "Sigma_2-SAT: exists x forall y phi(x,y)",
        },
        PHLevel {
            k: 3,
            sigma_k: "Sigma_3^P = NP^(NP^NP)",
            pi_k: "Pi_3^P",
            delta_k: "Delta_3^P",
            complete_problem: "Sigma_3-SAT: exists x forall y exists z phi(x,y,z)",
        },
    ]
}

/// If PH collapses to level k, then PH = Sigma_k^P.
pub fn ph_collapse_theorem() -> &'static str {
    "If Sigma_k^P = Pi_k^P, then forall j>=k: Sigma_j^P = Sigma_k^P. \
     Special case k=0: P = NP => PH = P. \
     Proof: oracle relativization -- Sigma_{k+1}^P = NP^{Sigma_k^P} = NP^{Pi_k^P} = Sigma_k^P. QED"
}

// ============================================================================
// P-IV-028: PSPACE and QBF
// ============================================================================

/// Evaluate a quantified boolean formula recursively in polynomial space.
///
/// forall x.phi(x) = phi(0) AND phi(1);  exists x.phi(x) = phi(0) OR phi(1).
/// Each variable eliminated uses O(1) extra space -> total O(n) space.
pub fn eval_qbf(
    quantifiers: &[(bool, usize)], // (is_forall, variable_index)
    values: &mut Vec<bool>,
    eval_matrix: &dyn Fn(&[bool]) -> bool,
) -> QBFResult {
    match quantifiers.split_first() {
        None => QBFResult {
            formula_description: format!("matrix({:?})", values),
            is_true: eval_matrix(values),
            space_used: values.len(),
        },
        Some((&(is_forall, var_idx), rest)) => {
            values[var_idx] = false;
            let r0 = eval_qbf(rest, values, eval_matrix);
            values[var_idx] = true;
            let r1 = eval_qbf(rest, values, eval_matrix);
            let result = match is_forall {
                true => r0.is_true && r1.is_true,
                false => r0.is_true || r1.is_true,
            };
            QBFResult {
                formula_description: format!(
                    "{}x{}.({} {} {})",
                    match is_forall {
                        true => "forall",
                        false => "exists",
                    },
                    var_idx,
                    r0.is_true,
                    match is_forall {
                        true => "AND",
                        false => "OR",
                    },
                    r1.is_true
                ),
                is_true: result,
                space_used: values.len(), // polynomial!
            }
        }
    }
}

// ============================================================================
// P-IV-030: Martin-Lof Randomness
// ============================================================================

/// ML-randomness criterion: omega is random iff K(omega|n) >= n - c for some c, all n.
pub fn ml_randomness_criterion() -> &'static str {
    "omega is Martin-Lof random iff exists c forall n: K(omega|n) >= n - c, \
     where K is prefix-free Kolmogorov complexity. \
     Equivalently: omega passes every effective statistical test \
     (is not in any effectively null G_delta set). \
     The two definitions are equivalent (Schnorr-Levin theorem)."
}

// ============================================================================
// P-IV-036: Church-Turing-Deutsch Principle
// ============================================================================

pub fn ctd_principle() -> &'static str {
    "Every finitely realizable physical system can be perfectly simulated \
     by a universal quantum computer operating by finite means. \
     Classical CT: computability boundary (what CAN be computed). \
     CTD: efficiency boundary (what can be computed EFFICIENTLY). \
     BQP >= BPP (believed): factoring in BQP \\ BPP (if factoring not in BPP). \
     Standard CT is preserved: quantum and classical compute the same functions."
}

// ============================================================================
// P-IV-043: Von Neumann Minimax Theorem
// ============================================================================

/// Solve 2x2 zero-sum game: max_x min_y x^T A y = min_y max_x x^T A y.
pub fn minimax_2x2(a: [[f64; 2]; 2]) -> MinimaxSolution {
    // Check for saddle point (pure strategy NE)
    let row_mins = [a[0][0].min(a[0][1]), a[1][0].min(a[1][1])];
    let col_maxs = [a[0][0].max(a[1][0]), a[0][1].max(a[1][1])];
    let maximin = row_mins[0].max(row_mins[1]);
    let minimax = col_maxs[0].min(col_maxs[1]);

    match (maximin - minimax).abs() < 1e-10 {
        true => {
            // Pure strategy saddle point
            let i = match row_mins[0] >= row_mins[1] {
                true => 0,
                false => 1,
            };
            let j = match col_maxs[0] <= col_maxs[1] {
                true => 0,
                false => 1,
            };
            let mut rs = [0.0; 2];
            rs[i] = 1.0;
            let mut cs = [0.0; 2];
            cs[j] = 1.0;
            MinimaxSolution {
                payoff_matrix: a,
                value: a[i][j],
                row_strategy: rs,
                col_strategy: cs,
            }
        }
        false => {
            // Mixed strategy: p = (a_22 - a_21) / (a_11 - a_12 - a_21 + a_22)
            let denom = a[0][0] - a[0][1] - a[1][0] + a[1][1];
            let p = (a[1][1] - a[1][0]) / denom;
            let q = (a[1][1] - a[0][1]) / denom;
            let value = p * (q * a[0][0] + (1.0 - q) * a[0][1])
                + (1.0 - p) * (q * a[1][0] + (1.0 - q) * a[1][1]);
            MinimaxSolution {
                payoff_matrix: a,
                value,
                row_strategy: [p, 1.0 - p],
                col_strategy: [q, 1.0 - q],
            }
        }
    }
}

// ============================================================================
// P-IV-046: Universal Approximation Theorem
// ============================================================================

pub fn universal_approximation_statement() -> &'static str {
    "forall continuous f: K->R on compact K subset R^n, forall eps>0, \
     exists single-hidden-layer network g(x) = Sum_i alpha_i sigma(w_i.x + b_i) \
     with non-polynomial activation sigma s.t. ||f - g||_inf < eps. \
     (Cybenko 1989 for sigmoidal sigma; Hornik 1991 generalized.) \
     CAVEAT: existence only -- no bound on hidden units, no guarantee SGD finds it."
}

// ============================================================================
// P-IV-096: Shor's Algorithm
// ============================================================================

/// Shor's algorithm analysis for factoring N.
pub fn shor_analysis(n: u64, a: u64) -> ShorAnalysis {
    // Find order r of a mod N (classical simulation for small N)
    let r = (1..n).find(|&k| mod_pow(a, k, n) == 1);
    let (f1, f2) = match r {
        Some(r) if r % 2 == 0 => {
            let x = mod_pow(a, r / 2, n);
            let g1 = gcd(x.wrapping_add(1), n);
            let g2 = gcd(x.wrapping_sub(1).max(1), n);
            match (g1 > 1 && g1 < n, g2 > 1 && g2 < n) {
                (true, _) => (Some(g1), Some(n / g1)),
                (_, true) => (Some(g2), Some(n / g2)),
                _ => (None, None),
            }
        }
        _ => (None, None),
    };
    let qft_size = (2.0 * (n as f64).log2()).ceil() as u64;
    ShorAnalysis {
        n_to_factor: n,
        random_base: a,
        period: r,
        factor_1: f1,
        factor_2: f2,
        qft_register_size: qft_size,
    }
}

fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    (0..64).for_each(|_| match exp > 0 {
        true => {
            match exp % 2 == 1 {
                true => {
                    result = result.wrapping_mul(base) % modulus;
                }
                false => {}
            }
            exp /= 2;
            base = base.wrapping_mul(base) % modulus;
        }
        false => {}
    });
    result
}

fn gcd(a: u64, b: u64) -> u64 {
    match b {
        0 => a,
        _ => gcd(b, a % b),
    }
}

// ============================================================================
// P-IV-097: Constructor Theory
// ============================================================================

pub fn constructor_theory_tasks() -> Vec<ConstructorTask> {
    vec![
        ConstructorTask {
            name: "Bit flip",
            input_state: "|0>",
            output_state: "|1>",
            is_possible: true,
            reason: "NOT gate is a constructor for this task",
        },
        ConstructorTask {
            name: "Entropy decrease (no side effects)",
            input_state: "Thermal equilibrium",
            output_state: "Lower entropy (no record)",
            is_possible: false,
            reason:
                "Second law: resetting a thermodynamic variable without side effects is impossible",
        },
        ConstructorTask {
            name: "Cloning quantum state",
            input_state: "|psi> (unknown)",
            output_state: "|psi> x |psi>",
            is_possible: false,
            reason:
                "No-cloning theorem: quantum states are superinformation, not classical information",
        },
        ConstructorTask {
            name: "Classical copying",
            input_state: "bit b in {0,1}",
            output_state: "(b, b)",
            is_possible: true,
            reason: "Classical information CAN be cloned -- this defines information variables",
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cook_levin_polynomial() {
        let enc = cook_levin_tableau(100, 100);
        assert!(enc.total_formula_size.contains("polynomial"));
    }

    #[test]
    fn test_polynomial_hierarchy_levels() {
        let ph = polynomial_hierarchy();
        assert_eq!(ph[0].sigma_k, "Sigma_0^P = P");
        assert_eq!(ph[1].sigma_k, "Sigma_1^P = NP");
    }

    #[test]
    fn test_qbf_forall_x_x() {
        // forall x. x -> evaluates to false (x=0 is false)
        let mut vals = vec![false];
        let result = eval_qbf(&[(true, 0)], &mut vals, &|v: &[bool]| v[0]);
        assert!(!result.is_true, "forall x.x is false");
    }

    #[test]
    fn test_qbf_exists_x_x() {
        // exists x. x -> evaluates to true (x=1 is true)
        let mut vals = vec![false];
        let result = eval_qbf(&[(false, 0)], &mut vals, &|v: &[bool]| v[0]);
        assert!(result.is_true, "exists x.x is true");
    }

    #[test]
    fn test_minimax_saddle_point() {
        // Game with saddle point: [[1,3],[0,2]]
        // Row player: max of row mins: max(1,0)=1. Col player: min of col maxs: min(1,3)=1.
        let sol = minimax_2x2([[1.0, 3.0], [0.0, 2.0]]);
        assert!((sol.value - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_minimax_mixed() {
        // A = [[3, -1], [-2, 4]]: no saddle point
        let sol = minimax_2x2([[3.0, -1.0], [-2.0, 4.0]]);
        // Value = (3.4 - (-1).(-2))/(3+4-(-1)-(-2)) = (12-2)/10 = 1.0
        assert!(
            (sol.value - 1.0).abs() < 0.1,
            "Minimax value approx 1.0, got {}",
            sol.value
        );
        assert!(
            sol.row_strategy[0] > 0.0 && sol.row_strategy[0] < 1.0,
            "Mixed strategy"
        );
    }

    #[test]
    fn test_shor_factor_15() {
        let s = shor_analysis(15, 7);
        assert!(s.period.is_some(), "Order of 7 mod 15 should exist");
        // 7^4 = 2401 mod 15 = 1, so period = 4
        assert_eq!(s.period, Some(4), "ord(7 mod 15) = 4");
        // 7^2 = 49 mod 15 = 4. gcd(5, 15) = 5, gcd(3, 15) = 3
        assert!(
            s.factor_1.is_some() && s.factor_2.is_some(),
            "Should find factors of 15"
        );
        let f1 = s.factor_1.unwrap();
        let f2 = s.factor_2.unwrap();
        assert_eq!(f1 * f2, 15, "Factors multiply to 15");
    }

    #[test]
    fn test_constructor_theory_cloning() {
        let tasks = constructor_theory_tasks();
        let clone_q = tasks
            .iter()
            .find(|t| t.name == "Cloning quantum state")
            .unwrap();
        assert!(!clone_q.is_possible, "Quantum cloning is impossible");
        let clone_c = tasks
            .iter()
            .find(|t| t.name == "Classical copying")
            .unwrap();
        assert!(clone_c.is_possible, "Classical copying is possible");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__computation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__computation.rs bytes=12785 sha256=cfea002f8b9db3d3691cde14b9b4c9dc489d1205bec4a8dd12ecde32ac5f4373

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct TableauEncoding {
    pub n_variables: usize,
    pub n_clauses: usize,
    pub cell_variables: &'static str,
    pub transition_clauses: &'static str,
    pub initial_clauses: &'static str,
    pub accept_clause: &'static str,
    pub total_formula_size: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PHLevel {
    pub k: usize,
    pub sigma_k: &'static str,
    pub pi_k: &'static str,
    pub delta_k: &'static str,
    pub complete_problem: &'static str,
}

#[derive(Debug, Clone)]
pub struct QBFResult {
    pub formula_description: String,
    pub is_true: bool,
    pub space_used: usize,
}

#[derive(Debug, Clone)]
pub struct MinimaxSolution {
    pub payoff_matrix: [[f64; 2]; 2],
    pub value: f64,
    pub row_strategy: [f64; 2],
    pub col_strategy: [f64; 2],
}

#[derive(Debug, Clone)]
pub struct ShorAnalysis {
    pub n_to_factor: u64,
    pub random_base: u64,
    pub period: Option<u64>,
    pub factor_1: Option<u64>,
    pub factor_2: Option<u64>,
    pub qft_register_size: u64,
}

#[derive(Debug, Clone)]
pub struct ConstructorTask {
    pub name: &'static str,
    pub input_state: &'static str,
    pub output_state: &'static str,
    pub is_possible: bool,
    pub reason: &'static str,
}

pub fn cook_levin_tableau(time_bound: usize, tape_size: usize) -> TableauEncoding {
    let cells = time_bound * tape_size;
    TableauEncoding {
        n_variables: cells * 3, // approx: 3 symbols per cell
        n_clauses: cells * 10,  // approx: window clauses + init + accept
        cell_variables: "x_{i,j,s}: row i, column j, symbol s",
        transition_clauses: "For each 2x3 window: consistent with exists transition of M",
        initial_clauses: "Row 0 encodes initial configuration (input on tape)",
        accept_clause: "exists row i, column j: x_{i,j,q_accept} = true",
        total_formula_size: "O(t(n)^2 . |Gamma|^2) -- polynomial in input size",
    }
}

pub fn polynomial_hierarchy() -> Vec<PHLevel> {
    vec![
        PHLevel {
            k: 0,
            sigma_k: "Sigma_0^P = P",
            pi_k: "Pi_0^P = P",
            delta_k: "Delta_0^P = P",
            complete_problem: "CIRCUIT-VALUE",
        },
        PHLevel {
            k: 1,
            sigma_k: "Sigma_1^P = NP",
            pi_k: "Pi_1^P = coNP",
            delta_k: "Delta_1^P = P",
            complete_problem: "SAT (Sigma_1), TAUTOLOGY (Pi_1)",
        },
        PHLevel {
            k: 2,
            sigma_k: "Sigma_2^P = NP^NP",
            pi_k: "Pi_2^P = coNP^NP",
            delta_k: "Delta_2^P = P^NP",
            complete_problem: "Sigma_2-SAT: exists x forall y phi(x,y)",
        },
        PHLevel {
            k: 3,
            sigma_k: "Sigma_3^P = NP^(NP^NP)",
            pi_k: "Pi_3^P",
            delta_k: "Delta_3^P",
            complete_problem: "Sigma_3-SAT: exists x forall y exists z phi(x,y,z)",
        },
    ]
}

pub fn ph_collapse_theorem() -> &'static str {
    "If Sigma_k^P = Pi_k^P, then forall j>=k: Sigma_j^P = Sigma_k^P. \
     Special case k=0: P = NP => PH = P. \
     Proof: oracle relativization -- Sigma_{k+1}^P = NP^{Sigma_k^P} = NP^{Pi_k^P} = Sigma_k^P. QED"
}

pub fn eval_qbf(
    quantifiers: &[(bool, usize)], // (is_forall, variable_index)
    values: &mut Vec<bool>,
    eval_matrix: &dyn Fn(&[bool]) -> bool,
) -> QBFResult {
    match quantifiers.split_first() {
        None => QBFResult {
            formula_description: format!("matrix({:?})", values),
            is_true: eval_matrix(values),
            space_used: values.len(),
        },
        Some((&(is_forall, var_idx), rest)) => {
            values[var_idx] = false;
            let r0 = eval_qbf(rest, values, eval_matrix);
            values[var_idx] = true;
            let r1 = eval_qbf(rest, values, eval_matrix);
            let result = match is_forall {
                true => r0.is_true && r1.is_true,
                false => r0.is_true || r1.is_true,
            };
            QBFResult {
                formula_description: format!(
                    "{}x{}.({} {} {})",
                    match is_forall {
                        true => "forall",
                        false => "exists",
                    },
                    var_idx,
                    r0.is_true,
                    match is_forall {
                        true => "AND",
                        false => "OR",
                    },
                    r1.is_true
                ),
                is_true: result,
                space_used: values.len(), // polynomial!
            }
        }
    }
}

pub fn ml_randomness_criterion() -> &'static str {
    "omega is Martin-Lof random iff exists c forall n: K(omega|n) >= n - c, \
     where K is prefix-free Kolmogorov complexity. \
     Equivalently: omega passes every effective statistical test \
     (is not in any effectively null G_delta set). \
     The two definitions are equivalent (Schnorr-Levin theorem)."
}

pub fn ctd_principle() -> &'static str {
    "Every finitely realizable physical system can be perfectly simulated \
     by a universal quantum computer operating by finite means. \
     Classical CT: computability boundary (what CAN be computed). \
     CTD: efficiency boundary (what can be computed EFFICIENTLY). \
     BQP >= BPP (believed): factoring in BQP \\ BPP (if factoring not in BPP). \
     Standard CT is preserved: quantum and classical compute the same functions."
}

pub fn minimax_2x2(a: [[f64; 2]; 2]) -> MinimaxSolution {
    let row_mins = [a[0][0].min(a[0][1]), a[1][0].min(a[1][1])];
    let col_maxs = [a[0][0].max(a[1][0]), a[0][1].max(a[1][1])];
    let maximin = row_mins[0].max(row_mins[1]);
    let minimax = col_maxs[0].min(col_maxs[1]);

    match (maximin - minimax).abs() < 1e-10 {
        true => {
            let i = match row_mins[0] >= row_mins[1] {
                true => 0,
                false => 1,
            };
            let j = match col_maxs[0] <= col_maxs[1] {
                true => 0,
                false => 1,
            };
            let mut rs = [0.0; 2];
            rs[i] = 1.0;
            let mut cs = [0.0; 2];
            cs[j] = 1.0;
            MinimaxSolution {
                payoff_matrix: a,
                value: a[i][j],
                row_strategy: rs,
                col_strategy: cs,
            }
        }
        false => {
            let denom = a[0][0] - a[0][1] - a[1][0] + a[1][1];
            let p = (a[1][1] - a[1][0]) / denom;
            let q = (a[1][1] - a[0][1]) / denom;
            let value = p * (q * a[0][0] + (1.0 - q) * a[0][1])
                + (1.0 - p) * (q * a[1][0] + (1.0 - q) * a[1][1]);
            MinimaxSolution {
                payoff_matrix: a,
                value,
                row_strategy: [p, 1.0 - p],
                col_strategy: [q, 1.0 - q],
            }
        }
    }
}

pub fn universal_approximation_statement() -> &'static str {
    "forall continuous f: K->R on compact K subset R^n, forall eps>0, \
     exists single-hidden-layer network g(x) = Sum_i alpha_i sigma(w_i.x + b_i) \
     with non-polynomial activation sigma s.t. ||f - g||_inf < eps. \
     (Cybenko 1989 for sigmoidal sigma; Hornik 1991 generalized.) \
     CAVEAT: existence only -- no bound on hidden units, no guarantee SGD finds it."
}

pub fn shor_analysis(n: u64, a: u64) -> ShorAnalysis {
    let r = (1..n).find(|&k| mod_pow(a, k, n) == 1);
    let (f1, f2) = match r {
        Some(r) if r % 2 == 0 => {
            let x = mod_pow(a, r / 2, n);
            let g1 = gcd(x.wrapping_add(1), n);
            let g2 = gcd(x.wrapping_sub(1).max(1), n);
            match (g1 > 1 && g1 < n, g2 > 1 && g2 < n) {
                (true, _) => (Some(g1), Some(n / g1)),
                (_, true) => (Some(g2), Some(n / g2)),
                _ => (None, None),
            }
        }
        _ => (None, None),
    };
    let qft_size = (2.0 * (n as f64).log2()).ceil() as u64;
    ShorAnalysis {
        n_to_factor: n,
        random_base: a,
        period: r,
        factor_1: f1,
        factor_2: f2,
        qft_register_size: qft_size,
    }
}

fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    (0..64).for_each(|_| match exp > 0 {
        true => {
            match exp % 2 == 1 {
                true => {
                    result = result.wrapping_mul(base) % modulus;
                }
                false => {}
            }
            exp /= 2;
            base = base.wrapping_mul(base) % modulus;
        }
        false => {}
    });
    result
}

fn gcd(a: u64, b: u64) -> u64 {
    match b {
        0 => a,
        _ => gcd(b, a % b),
    }
}

pub fn constructor_theory_tasks() -> Vec<ConstructorTask> {
    vec![
        ConstructorTask {
            name: "Bit flip",
            input_state: "|0>",
            output_state: "|1>",
            is_possible: true,
            reason: "NOT gate is a constructor for this task",
        },
        ConstructorTask {
            name: "Entropy decrease (no side effects)",
            input_state: "Thermal equilibrium",
            output_state: "Lower entropy (no record)",
            is_possible: false,
            reason:
                "Second law: resetting a thermodynamic variable without side effects is impossible",
        },
        ConstructorTask {
            name: "Cloning quantum state",
            input_state: "|psi> (unknown)",
            output_state: "|psi> x |psi>",
            is_possible: false,
            reason:
                "No-cloning theorem: quantum states are superinformation, not classical information",
        },
        ConstructorTask {
            name: "Classical copying",
            input_state: "bit b in {0,1}",
            output_state: "(b, b)",
            is_possible: true,
            reason: "Classical information CAN be cloned -- this defines information variables",
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cook_levin_polynomial() {
        let enc = cook_levin_tableau(100, 100);
        assert!(enc.total_formula_size.contains("polynomial"));
    }

    #[test]
    fn test_polynomial_hierarchy_levels() {
        let ph = polynomial_hierarchy();
        assert_eq!(ph[0].sigma_k, "Sigma_0^P = P");
        assert_eq!(ph[1].sigma_k, "Sigma_1^P = NP");
    }

    #[test]
    fn test_qbf_forall_x_x() {
        let mut vals = vec![false];
        let result = eval_qbf(&[(true, 0)], &mut vals, &|v: &[bool]| v[0]);
        assert!(!result.is_true, "forall x.x is false");
    }

    #[test]
    fn test_qbf_exists_x_x() {
        let mut vals = vec![false];
        let result = eval_qbf(&[(false, 0)], &mut vals, &|v: &[bool]| v[0]);
        assert!(result.is_true, "exists x.x is true");
    }

    #[test]
    fn test_minimax_saddle_point() {
        let sol = minimax_2x2([[1.0, 3.0], [0.0, 2.0]]);
        assert!((sol.value - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_minimax_mixed() {
        let sol = minimax_2x2([[3.0, -1.0], [-2.0, 4.0]]);
        assert!(
            (sol.value - 1.0).abs() < 0.1,
            "Minimax value approx 1.0, got {}",
            sol.value
        );
        assert!(
            sol.row_strategy[0] > 0.0 && sol.row_strategy[0] < 1.0,
            "Mixed strategy"
        );
    }

    #[test]
    fn test_shor_factor_15() {
        let s = shor_analysis(15, 7);
        assert!(s.period.is_some(), "Order of 7 mod 15 should exist");
        assert_eq!(s.period, Some(4), "ord(7 mod 15) = 4");
        assert!(
            s.factor_1.is_some() && s.factor_2.is_some(),
            "Should find factors of 15"
        );
        let f1 = s.factor_1.unwrap();
        let f2 = s.factor_2.unwrap();
        assert_eq!(f1 * f2, 15, "Factors multiply to 15");
    }

    #[test]
    fn test_constructor_theory_cloning() {
        let tasks = constructor_theory_tasks();
        let clone_q = tasks
            .iter()
            .find(|t| t.name == "Cloning quantum state")
            .unwrap();
        assert!(!clone_q.is_possible, "Quantum cloning is impossible");
        let clone_c = tasks
            .iter()
            .find(|t| t.name == "Classical copying")
            .unwrap();
        assert!(clone_c.is_possible, "Classical copying is possible");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__computation.rs
