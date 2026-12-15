// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__game_theory.rs bytes=13516 sha256=249585f224647c0f77a27769f00966739141c19816f2f843b1b65a70dc31bbaa
//! Game theory and algorithms: Nash equilibrium, ESS Hawk-Dove, Dijkstra, Master theorem
//!
//! P-IV-039: Master theorem case analysis
//! P-IV-040: Dijkstra shortest-path morphism
//! P-IV-047: Nash equilibrium (2x2 bimatrix)
//! P-IV-049: ESS Hawk-Dove computation
//! P-IV-064: Fundamental group pi_1(S^1) = Z via winding

use std::f64::consts::PI;

/// Master theorem case for T(n) = aT(n/b) + O(n^d).
#[derive(Debug, Clone)]
pub struct MasterCase {
    pub a: f64,
    pub b: f64,
    pub d: f64,
    pub log_b_a: f64,
    pub case: MasterCaseType,
    pub complexity: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MasterCaseType {
    Case1, // d < log_b(a) -> O(n^{log_b a})
    Case2, // d = log_b(a) -> O(n^d log n)
    Case3, // d > log_b(a) -> O(n^d)
}

/// Dijkstra shortest-path result.
#[derive(Debug, Clone)]
pub struct ShortestPaths {
    pub source: usize,
    pub distances: Vec<f64>,
    pub predecessors: Vec<Option<usize>>,
}

/// A 2x2 bimatrix game.
#[derive(Debug, Clone)]
pub struct BimatrixGame {
    pub p1_payoffs: [[f64; 2]; 2],
    pub p2_payoffs: [[f64; 2]; 2],
}

/// Nash equilibrium (possibly mixed).
#[derive(Debug, Clone)]
pub struct NashEquilibrium {
    pub p1_strategy: [f64; 2], // probability of each action
    pub p2_strategy: [f64; 2],
    pub is_pure: bool,
    pub p1_payoff: f64,
    pub p2_payoff: f64,
}

/// ESS (Evolutionarily Stable Strategy) analysis.
#[derive(Debug, Clone)]
pub struct ESSAnalysis {
    pub v: f64,               // resource value
    pub c: f64,               // cost of fighting
    pub ess_probability: f64, // p* = V/C for mixed ESS
    pub is_mixed: bool,
    pub expected_payoff: f64,
}

/// Winding number for pi_1(S^1).
#[derive(Debug, Clone)]
pub struct WindingNumber {
    pub path_description: String,
    pub winding: i64,
    pub homotopy_class: i64,
}

// ============================================================================
// P-IV-039: Master Theorem
// ============================================================================

/// Apply the Master Theorem to T(n) = aT(n/b) + O(n^d).
pub fn master_theorem(a: f64, b: f64, d: f64) -> MasterCase {
    let log_b_a = a.ln() / b.ln();
    let case = match () {
        _ if (d - log_b_a).abs() < 1e-10 => MasterCaseType::Case2,
        _ if d < log_b_a => MasterCaseType::Case1,
        _ => MasterCaseType::Case3,
    };
    let complexity = match case {
        MasterCaseType::Case1 => "O(n^{log_b(a)})",
        MasterCaseType::Case2 => "O(n^d . log n)",
        MasterCaseType::Case3 => "O(n^d)",
    };
    MasterCase {
        a,
        b,
        d,
        log_b_a,
        case,
        complexity,
    }
}

/// Mergesort: T(n) = 2T(n/2) + O(n) -> Case 2 -> O(n log n).
pub fn mergesort_complexity() -> MasterCase {
    master_theorem(2.0, 2.0, 1.0)
}

/// Karatsuba: T(n) = 3T(n/2) + O(n) -> Case 1 -> O(n^{log_2 3}) approx O(n^{1.585}).
pub fn karatsuba_complexity() -> MasterCase {
    master_theorem(3.0, 2.0, 1.0)
}

/// Strassen: T(n) = 7T(n/2) + O(n^2) -> Case 1 -> O(n^{log_2 7}) approx O(n^{2.807}).
pub fn strassen_complexity() -> MasterCase {
    master_theorem(7.0, 2.0, 2.0)
}

// ============================================================================
// P-IV-040: Dijkstra's Shortest Path
// ============================================================================

/// Dijkstra's algorithm as a pure morphism.
/// Input: adjacency list with weights, source vertex.
/// Output: shortest distances and predecessor map.
///
/// Note: uses a simple O(V^2) scan instead of priority queue to avoid
/// mutable heap state. The categorical structure is preserved.
pub fn dijkstra(adj: &[Vec<(usize, f64)>], source: usize) -> ShortestPaths {
    let n = adj.len();
    let inf = f64::INFINITY;

    // Initial state: (distances, predecessors, visited)
    let init_dist: Vec<f64> = (0..n)
        .map(|i| match i == source {
            true => 0.0,
            false => inf,
        })
        .collect();
    let init_pred: Vec<Option<usize>> = vec![None; n];
    let init_visited: Vec<bool> = vec![false; n];

    // Fold over V iterations, each time extracting the min-distance unvisited vertex
    let (distances, predecessors, _) = (0..n).fold(
        (init_dist, init_pred, init_visited),
        |(dist, pred, visited), _| {
            // Find unvisited vertex with minimum distance
            let u_opt = (0..n).filter(|&v| !visited[v]).min_by(|&a, &b| {
                dist[a]
                    .partial_cmp(&dist[b])
                    .unwrap_or(std::cmp::Ordering::Equal)
            });

            match u_opt {
                None => (dist, pred, visited),
                Some(u) => {
                    let mut new_dist = dist.clone();
                    let mut new_pred = pred.clone();
                    let mut new_visited = visited.clone();
                    new_visited[u] = true;

                    // Relax all neighbors of u
                    adj[u].iter().for_each(|&(v, w)| {
                        let alt = new_dist[u] + w;
                        match alt < new_dist[v] {
                            true => {
                                new_dist[v] = alt;
                                new_pred[v] = Some(u);
                            }
                            false => {}
                        }
                    });

                    (new_dist, new_pred, new_visited)
                }
            }
        },
    );

    ShortestPaths {
        source,
        distances,
        predecessors,
    }
}

// ============================================================================
// P-IV-047: Nash Equilibrium (2x2 Bimatrix Game)
// ============================================================================

/// Find all Nash equilibria of a 2x2 bimatrix game.
///
/// For mixed NE: p_1 makes P2 indifferent, p_2 makes P1 indifferent.
/// P2 indifferent: q.a_11 + (1-q).a_12 = q.a_21 + (1-q).a_22 for P2's payoffs.
pub fn find_nash_equilibria(game: &BimatrixGame) -> Vec<NashEquilibrium> {
    let mut equilibria = Vec::new();

    // Check all 4 pure strategy profiles
    let pure_profiles: [(usize, usize); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
    pure_profiles.iter().for_each(|&(i, j)| {
        let p1_br = game.p1_payoffs[i][j] >= game.p1_payoffs[1 - i][j];
        let p2_br = game.p2_payoffs[i][j] >= game.p2_payoffs[i][1 - j];
        match p1_br && p2_br {
            true => {
                let mut s1 = [0.0; 2];
                let mut s2 = [0.0; 2];
                s1[i] = 1.0;
                s2[j] = 1.0;
                equilibria.push(NashEquilibrium {
                    p1_strategy: s1,
                    p2_strategy: s2,
                    is_pure: true,
                    p1_payoff: game.p1_payoffs[i][j],
                    p2_payoff: game.p2_payoffs[i][j],
                });
            }
            false => {}
        }
    });

    // Check for mixed NE: P1 mixes with prob p on row 0
    // P2 must be indifferent: p.B_00 + (1-p).B_10 = p.B_01 + (1-p).B_11
    let b = &game.p2_payoffs;
    let denom_p = (b[0][0] - b[1][0]) - (b[0][1] - b[1][1]);
    let a = &game.p1_payoffs;
    let denom_q = (a[0][0] - a[0][1]) - (a[1][0] - a[1][1]);

    match (denom_p.abs() > 1e-10, denom_q.abs() > 1e-10) {
        (true, true) => {
            let p = (b[1][1] - b[1][0]) / denom_p;
            let q = (a[1][1] - a[0][1]) / denom_q;
            match p > 0.0 && p < 1.0 && q > 0.0 && q < 1.0 {
                true => {
                    let p1_pay = p * (q * a[0][0] + (1.0 - q) * a[0][1])
                        + (1.0 - p) * (q * a[1][0] + (1.0 - q) * a[1][1]);
                    let p2_pay = p * (q * b[0][0] + (1.0 - q) * b[0][1])
                        + (1.0 - p) * (q * b[1][0] + (1.0 - q) * b[1][1]);
                    equilibria.push(NashEquilibrium {
                        p1_strategy: [p, 1.0 - p],
                        p2_strategy: [q, 1.0 - q],
                        is_pure: false,
                        p1_payoff: p1_pay,
                        p2_payoff: p2_pay,
                    });
                }
                false => {}
            }
        }
        _ => {}
    }

    equilibria
}

// ============================================================================
// P-IV-049: Evolutionarily Stable Strategies (Hawk-Dove)
// ============================================================================

/// Hawk-Dove game with V < C: unique mixed ESS at p* = V/C.
///
/// Payoff matrix:
///   H vs H: (V-C)/2
///   H vs D: V
///   D vs H: 0
///   D vs D: V/2
pub fn hawk_dove_ess(v: f64, c: f64) -> ESSAnalysis {
    let (is_mixed, p) = match v < c {
        true => (true, v / c), // V < C -> mixed ESS
        false => (false, 1.0), // V >= C -> pure Hawk ESS
    };
    let expected = match is_mixed {
        true => p * ((v - c) / 2.0) + (1.0 - p) * (v / 2.0), // against itself
        false => (v - c) / 2.0,
    };
    ESSAnalysis {
        v,
        c,
        ess_probability: p,
        is_mixed,
        expected_payoff: expected,
    }
}

// ============================================================================
// P-IV-064: Fundamental Group pi_1(S^1) = Z
// ============================================================================

/// Compute winding number of a loop on S^1 given as angle increments.
///
/// The covering space R -> S^1 via t |-> exp(2pi i t) lifts loops to paths in R.
/// The lift of a loop gamma starting at 1 in S^1 ends at n in Z,
/// where n is the winding number = homotopy class in pi_1(S^1).
pub fn winding_number(angle_increments: &[f64]) -> WindingNumber {
    let total_angle: f64 = angle_increments.iter().sum();
    let winding = (total_angle / (2.0 * PI)).round() as i64;
    WindingNumber {
        path_description: format!(
            "loop with {} segments, total angle = {:.4}pi",
            angle_increments.len(),
            total_angle / PI
        ),
        winding,
        homotopy_class: winding,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mergesort_case2() {
        let mc = mergesort_complexity();
        assert_eq!(mc.case, MasterCaseType::Case2, "Mergesort is Master Case 2");
        assert_eq!(mc.complexity, "O(n^d . log n)");
    }

    #[test]
    fn test_karatsuba_case1() {
        let mc = karatsuba_complexity();
        assert_eq!(mc.case, MasterCaseType::Case1, "Karatsuba is Master Case 1");
        assert!(
            mc.log_b_a > 1.58 && mc.log_b_a < 1.59,
            "log_2 3 approx 1.585"
        );
    }

    #[test]
    fn test_strassen_case1() {
        let mc = strassen_complexity();
        assert_eq!(mc.case, MasterCaseType::Case1, "Strassen is Master Case 1");
        assert!(
            mc.log_b_a > 2.80 && mc.log_b_a < 2.81,
            "log_2 7 approx 2.807"
        );
    }

    #[test]
    fn test_dijkstra_triangle() {
        // Triangle: 0->1 (w=1), 0->2 (w=4), 1->2 (w=2)
        let adj = vec![vec![(1, 1.0), (2, 4.0)], vec![(2, 2.0)], vec![]];
        let sp = dijkstra(&adj, 0);
        assert!((sp.distances[0] - 0.0).abs() < 1e-10);
        assert!((sp.distances[1] - 1.0).abs() < 1e-10);
        assert!(
            (sp.distances[2] - 3.0).abs() < 1e-10,
            "Shortest 0->2 is via 1: 1+2=3, not direct 4"
        );
        assert_eq!(
            sp.predecessors[2],
            Some(1),
            "Shortest path to 2 goes through 1"
        );
    }

    #[test]
    fn test_nash_prisoners_dilemma() {
        // Prisoner's dilemma: dominant strategy is Defect
        let game = BimatrixGame {
            p1_payoffs: [[3.0, 0.0], [5.0, 1.0]],
            p2_payoffs: [[3.0, 5.0], [0.0, 1.0]],
        };
        let eq = find_nash_equilibria(&game);
        assert!(!eq.is_empty(), "PD has at least one NE");
        // (Defect, Defect) = (row 1, col 1) should be a pure NE
        let defect_defect = eq
            .iter()
            .find(|e| e.is_pure && e.p1_strategy[1] == 1.0 && e.p2_strategy[1] == 1.0);
        assert!(defect_defect.is_some(), "(D,D) is a Nash equilibrium");
    }

    #[test]
    fn test_hawk_dove_mixed_ess() {
        let ess = hawk_dove_ess(4.0, 6.0);
        assert!(ess.is_mixed, "V<C should give mixed ESS");
        assert!(
            (ess.ess_probability - 4.0 / 6.0).abs() < 1e-10,
            "p* = V/C = 2/3"
        );
    }

    #[test]
    fn test_hawk_dove_pure_ess() {
        let ess = hawk_dove_ess(10.0, 6.0);
        assert!(!ess.is_mixed, "V>=C should give pure Hawk ESS");
        assert!((ess.ess_probability - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_winding_once() {
        let increments = vec![PI / 2.0, PI / 2.0, PI / 2.0, PI / 2.0]; // one full loop
        let w = winding_number(&increments);
        assert_eq!(w.winding, 1, "Four quarter-turns = winding number 1");
    }

    #[test]
    fn test_winding_minus_two() {
        let total = -4.0 * PI; // two loops backward
        let w = winding_number(&[total]);
        assert_eq!(w.winding, -2, "-4pi total angle = winding number -2");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__game_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__game_theory.rs bytes=10023 sha256=36ba2b99bdfa6058d06fa574adb4f371176ca7f4fbac8991d10c04c80c6c7881

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct MasterCase {
    pub a: f64,
    pub b: f64,
    pub d: f64,
    pub log_b_a: f64,
    pub case: MasterCaseType,
    pub complexity: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MasterCaseType {
    Case1, // d < log_b(a) -> O(n^{log_b a})
    Case2, // d = log_b(a) -> O(n^d log n)
    Case3, // d > log_b(a) -> O(n^d)
}

#[derive(Debug, Clone)]
pub struct ShortestPaths {
    pub source: usize,
    pub distances: Vec<f64>,
    pub predecessors: Vec<Option<usize>>,
}

#[derive(Debug, Clone)]
pub struct BimatrixGame {
    pub p1_payoffs: [[f64; 2]; 2],
    pub p2_payoffs: [[f64; 2]; 2],
}

#[derive(Debug, Clone)]
pub struct NashEquilibrium {
    pub p1_strategy: [f64; 2], // probability of each action
    pub p2_strategy: [f64; 2],
    pub is_pure: bool,
    pub p1_payoff: f64,
    pub p2_payoff: f64,
}

#[derive(Debug, Clone)]
pub struct ESSAnalysis {
    pub v: f64,               // resource value
    pub c: f64,               // cost of fighting
    pub ess_probability: f64, // p* = V/C for mixed ESS
    pub is_mixed: bool,
    pub expected_payoff: f64,
}

#[derive(Debug, Clone)]
pub struct WindingNumber {
    pub path_description: String,
    pub winding: i64,
    pub homotopy_class: i64,
}

pub fn master_theorem(a: f64, b: f64, d: f64) -> MasterCase {
    let log_b_a = a.ln() / b.ln();
    let case = match () {
        _ if (d - log_b_a).abs() < 1e-10 => MasterCaseType::Case2,
        _ if d < log_b_a => MasterCaseType::Case1,
        _ => MasterCaseType::Case3,
    };
    let complexity = match case {
        MasterCaseType::Case1 => "O(n^{log_b(a)})",
        MasterCaseType::Case2 => "O(n^d . log n)",
        MasterCaseType::Case3 => "O(n^d)",
    };
    MasterCase {
        a,
        b,
        d,
        log_b_a,
        case,
        complexity,
    }
}

pub fn mergesort_complexity() -> MasterCase {
    master_theorem(2.0, 2.0, 1.0)
}

pub fn karatsuba_complexity() -> MasterCase {
    master_theorem(3.0, 2.0, 1.0)
}

pub fn strassen_complexity() -> MasterCase {
    master_theorem(7.0, 2.0, 2.0)
}

pub fn dijkstra(adj: &[Vec<(usize, f64)>], source: usize) -> ShortestPaths {
    let n = adj.len();
    let inf = f64::INFINITY;

    let init_dist: Vec<f64> = (0..n)
        .map(|i| match i == source {
            true => 0.0,
            false => inf,
        })
        .collect();
    let init_pred: Vec<Option<usize>> = vec![None; n];
    let init_visited: Vec<bool> = vec![false; n];

    let (distances, predecessors, _) = (0..n).fold(
        (init_dist, init_pred, init_visited),
        |(dist, pred, visited), _| {
            let u_opt = (0..n).filter(|&v| !visited[v]).min_by(|&a, &b| {
                dist[a]
                    .partial_cmp(&dist[b])
                    .unwrap_or(std::cmp::Ordering::Equal)
            });

            match u_opt {
                None => (dist, pred, visited),
                Some(u) => {
                    let mut new_dist = dist.clone();
                    let mut new_pred = pred.clone();
                    let mut new_visited = visited.clone();
                    new_visited[u] = true;

                    adj[u].iter().for_each(|&(v, w)| {
                        let alt = new_dist[u] + w;
                        match alt < new_dist[v] {
                            true => {
                                new_dist[v] = alt;
                                new_pred[v] = Some(u);
                            }
                            false => {}
                        }
                    });

                    (new_dist, new_pred, new_visited)
                }
            }
        },
    );

    ShortestPaths {
        source,
        distances,
        predecessors,
    }
}

pub fn find_nash_equilibria(game: &BimatrixGame) -> Vec<NashEquilibrium> {
    let mut equilibria = Vec::new();

    let pure_profiles: [(usize, usize); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
    pure_profiles.iter().for_each(|&(i, j)| {
        let p1_br = game.p1_payoffs[i][j] >= game.p1_payoffs[1 - i][j];
        let p2_br = game.p2_payoffs[i][j] >= game.p2_payoffs[i][1 - j];
        match p1_br && p2_br {
            true => {
                let mut s1 = [0.0; 2];
                let mut s2 = [0.0; 2];
                s1[i] = 1.0;
                s2[j] = 1.0;
                equilibria.push(NashEquilibrium {
                    p1_strategy: s1,
                    p2_strategy: s2,
                    is_pure: true,
                    p1_payoff: game.p1_payoffs[i][j],
                    p2_payoff: game.p2_payoffs[i][j],
                });
            }
            false => {}
        }
    });

    let b = &game.p2_payoffs;
    let denom_p = (b[0][0] - b[1][0]) - (b[0][1] - b[1][1]);
    let a = &game.p1_payoffs;
    let denom_q = (a[0][0] - a[0][1]) - (a[1][0] - a[1][1]);

    match (denom_p.abs() > 1e-10, denom_q.abs() > 1e-10) {
        (true, true) => {
            let p = (b[1][1] - b[1][0]) / denom_p;
            let q = (a[1][1] - a[0][1]) / denom_q;
            match p > 0.0 && p < 1.0 && q > 0.0 && q < 1.0 {
                true => {
                    let p1_pay = p * (q * a[0][0] + (1.0 - q) * a[0][1])
                        + (1.0 - p) * (q * a[1][0] + (1.0 - q) * a[1][1]);
                    let p2_pay = p * (q * b[0][0] + (1.0 - q) * b[0][1])
                        + (1.0 - p) * (q * b[1][0] + (1.0 - q) * b[1][1]);
                    equilibria.push(NashEquilibrium {
                        p1_strategy: [p, 1.0 - p],
                        p2_strategy: [q, 1.0 - q],
                        is_pure: false,
                        p1_payoff: p1_pay,
                        p2_payoff: p2_pay,
                    });
                }
                false => {}
            }
        }
        _ => {}
    }

    equilibria
}

pub fn hawk_dove_ess(v: f64, c: f64) -> ESSAnalysis {
    let (is_mixed, p) = match v < c {
        true => (true, v / c), // V < C -> mixed ESS
        false => (false, 1.0), // V >= C -> pure Hawk ESS
    };
    let expected = match is_mixed {
        true => p * ((v - c) / 2.0) + (1.0 - p) * (v / 2.0), // against itself
        false => (v - c) / 2.0,
    };
    ESSAnalysis {
        v,
        c,
        ess_probability: p,
        is_mixed,
        expected_payoff: expected,
    }
}

pub fn winding_number(angle_increments: &[f64]) -> WindingNumber {
    let total_angle: f64 = angle_increments.iter().sum();
    let winding = (total_angle / (2.0 * PI)).round() as i64;
    WindingNumber {
        path_description: format!(
            "loop with {} segments, total angle = {:.4}pi",
            angle_increments.len(),
            total_angle / PI
        ),
        winding,
        homotopy_class: winding,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mergesort_case2() {
        let mc = mergesort_complexity();
        assert_eq!(mc.case, MasterCaseType::Case2, "Mergesort is Master Case 2");
        assert_eq!(mc.complexity, "O(n^d . log n)");
    }

    #[test]
    fn test_karatsuba_case1() {
        let mc = karatsuba_complexity();
        assert_eq!(mc.case, MasterCaseType::Case1, "Karatsuba is Master Case 1");
        assert!(
            mc.log_b_a > 1.58 && mc.log_b_a < 1.59,
            "log_2 3 approx 1.585"
        );
    }

    #[test]
    fn test_strassen_case1() {
        let mc = strassen_complexity();
        assert_eq!(mc.case, MasterCaseType::Case1, "Strassen is Master Case 1");
        assert!(
            mc.log_b_a > 2.80 && mc.log_b_a < 2.81,
            "log_2 7 approx 2.807"
        );
    }

    #[test]
    fn test_dijkstra_triangle() {
        let adj = vec![vec![(1, 1.0), (2, 4.0)], vec![(2, 2.0)], vec![]];
        let sp = dijkstra(&adj, 0);
        assert!((sp.distances[0] - 0.0).abs() < 1e-10);
        assert!((sp.distances[1] - 1.0).abs() < 1e-10);
        assert!(
            (sp.distances[2] - 3.0).abs() < 1e-10,
            "Shortest 0->2 is via 1: 1+2=3, not direct 4"
        );
        assert_eq!(
            sp.predecessors[2],
            Some(1),
            "Shortest path to 2 goes through 1"
        );
    }

    #[test]
    fn test_nash_prisoners_dilemma() {
        let game = BimatrixGame {
            p1_payoffs: [[3.0, 0.0], [5.0, 1.0]],
            p2_payoffs: [[3.0, 5.0], [0.0, 1.0]],
        };
        let eq = find_nash_equilibria(&game);
        assert!(!eq.is_empty(), "PD has at least one NE");
        let defect_defect = eq
            .iter()
            .find(|e| e.is_pure && e.p1_strategy[1] == 1.0 && e.p2_strategy[1] == 1.0);
        assert!(defect_defect.is_some(), "(D,D) is a Nash equilibrium");
    }

    #[test]
    fn test_hawk_dove_mixed_ess() {
        let ess = hawk_dove_ess(4.0, 6.0);
        assert!(ess.is_mixed, "V<C should give mixed ESS");
        assert!(
            (ess.ess_probability - 4.0 / 6.0).abs() < 1e-10,
            "p* = V/C = 2/3"
        );
    }

    #[test]
    fn test_hawk_dove_pure_ess() {
        let ess = hawk_dove_ess(10.0, 6.0);
        assert!(!ess.is_mixed, "V>=C should give pure Hawk ESS");
        assert!((ess.ess_probability - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_winding_once() {
        let increments = vec![PI / 2.0, PI / 2.0, PI / 2.0, PI / 2.0]; // one full loop
        let w = winding_number(&increments);
        assert_eq!(w.winding, 1, "Four quarter-turns = winding number 1");
    }

    #[test]
    fn test_winding_minus_two() {
        let total = -4.0 * PI; // two loops backward
        let w = winding_number(&[total]);
        assert_eq!(w.winding, -2, "-4pi total angle = winding number -2");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__game_theory.rs
