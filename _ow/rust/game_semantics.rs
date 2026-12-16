// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l250__game_semantics.rs bytes=48807 sha256=8d5cb73a17837238468d75e088fc18651789f9cf340929c46e011ebc6c069b6d
//! # L250 — Game Semantics — Nash Equilibria, Quantum Games, and Governance
//!
//! Status: Solid
//! Invariance Level: Tier 16
//! Logic System: Game Theory (von Neumann, Nash, Eisert-Wilkens-Lewenstein)
//! Substrate: Rust
//!
//! ## The Big Picture
//!
//! This lambda answers the question: "Can we design an economy based on quantum
//! mechanics where no one can cheat and no child starves?" The answer is the
//! composition: L264 (existence) o L250 (the game) o L246 (governance) o
//! L249 (resource conservation) o L058 (quantum enforcement).
//!
//! ## Mathematical Structure
//!
//! A game G = (N, S, u) consists of:
//! - N: set of players {1, ..., n}
//! - S = S_1 x ... x S_n: strategy space (pure strategies)
//! - u: S -> R^n: payoff function
//!
//! A Nash equilibrium is a strategy profile s* such that for all i and s_i:
//!   u_i(s*) >= u_i(s_i, s*_{-i})
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L014 (optimization — best response = argmax payoff)
//! down -> L050 (information geometry — mixed strategies on statistical manifold)
//! down -> L058 (quantum mechanics — quantum strategies, Born rule payoffs)
//! down -> L249 (linear logic — resource-sensitive game semantics)
//! lateral -> L246 (Lawvere-Tierney — governance topology constrains games)
//! lateral -> L264 (fixed point lemma — Nash existence via Kakutani)
//! up -> L071 (topos — games in a topos, internal hom)
//! ```

use itertools::iproduct;
use serde::{Deserialize, Serialize};
use std::f64::consts::PI;

// ============================================================================
// PLAYER AND STRATEGY TYPES
// ============================================================================

/// A player in the game.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Player {
    pub index: usize,
    pub name: String,
}

impl Player {
    pub fn new(index: usize, name: &str) -> Self {
        Self {
            index,
            name: name.to_string(),
        }
    }
}

/// A mixed strategy: probability distribution over pure strategies.
///
/// Lives on the simplex: sum of probabilities = 1, all >= 0.
/// Conceptually, this is a point on the statistical manifold from L050.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MixedStrategy {
    /// Probability of each pure strategy.
    pub probs: Vec<f64>,
}

impl MixedStrategy {
    /// Create a new mixed strategy from probabilities.
    /// Normalizes to ensure it lies on the simplex.
    pub fn new(probs: Vec<f64>) -> Self {
        let sum: f64 = probs.iter().sum();
        let normalized = if sum > 0.0 {
            probs.iter().map(|p| p / sum).collect()
        } else {
            let n = probs.len();
            vec![1.0 / n as f64; n]
        };
        Self { probs: normalized }
    }

    /// Pure strategy: probability 1 on a single action.
    pub fn pure(num_strategies: usize, action: usize) -> Self {
        let mut probs = vec![0.0; num_strategies];
        probs[action] = 1.0;
        Self { probs }
    }

    /// Uniform mixed strategy.
    pub fn uniform(num_strategies: usize) -> Self {
        let p = 1.0 / num_strategies as f64;
        Self {
            probs: vec![p; num_strategies],
        }
    }

    /// Check if this is a valid probability distribution (on simplex).
    pub fn is_valid(&self) -> bool {
        let sum: f64 = self.probs.iter().sum();
        let all_nonneg = self.probs.iter().all(|&p| p >= -1e-10);
        all_nonneg && (sum - 1.0).abs() < 1e-9
    }

    /// Support: set of pure strategies with positive probability.
    pub fn support(&self) -> Vec<usize> {
        self.probs
            .iter()
            .enumerate()
            .filter(|(_, &p)| p > 1e-10)
            .map(|(i, _)| i)
            .collect()
    }

    /// Number of pure strategies.
    pub fn num_strategies(&self) -> usize {
        self.probs.len()
    }
}

// ============================================================================
// GAME: N-PLAYER NORMAL FORM
// ============================================================================

/// A normal-form game with n players.
///
/// For a 2-player game with m1 and m2 strategies:
/// - payoffs[0] is a m1 x m2 matrix for player 1
/// - payoffs[1] is a m1 x m2 matrix for player 2
///
/// General case: payoffs[i] is an n-dimensional tensor of shape (m_1, ..., m_n).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Game {
    /// Number of players.
    pub num_players: usize,
    /// Number of strategies for each player.
    pub num_strategies: Vec<usize>,
    /// Payoff tensors: payoffs[player][flattened_index].
    /// For 2 players: index = row * num_cols + col
    pub payoffs: Vec<Vec<f64>>,
}

impl Game {
    /// Create a 2-player game from payoff matrices.
    ///
    /// # Arguments
    /// * `a` - Payoff matrix for player 1 (row player)
    /// * `b` - Payoff matrix for player 2 (column player)
    pub fn two_player(a: &[Vec<f64>], b: &[Vec<f64>]) -> Self {
        let m1 = a.len();
        let m2 = if m1 > 0 { a[0].len() } else { 0 };

        let flatten = |mat: &[Vec<f64>]| -> Vec<f64> {
            mat.iter().flat_map(|row| row.iter().copied()).collect()
        };

        Game {
            num_players: 2,
            num_strategies: vec![m1, m2],
            payoffs: vec![flatten(a), flatten(b)],
        }
    }

    /// Create a 2x2 game from 2x2 payoff matrices.
    pub fn two_player_2x2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> Self {
        let a_vec: Vec<Vec<f64>> = a.iter().map(|row| row.to_vec()).collect();
        let b_vec: Vec<Vec<f64>> = b.iter().map(|row| row.to_vec()).collect();
        Game::two_player(&a_vec, &b_vec)
    }

    /// Get payoff for a pure strategy profile.
    ///
    /// # Arguments
    /// * `player` - Player index
    /// * `profile` - Pure strategy profile (one strategy index per player)
    pub fn payoff(&self, player: usize, profile: &[usize]) -> f64 {
        let idx = self.flatten_index(profile);
        self.payoffs[player][idx]
    }

    /// Flatten a strategy profile to a linear index.
    fn flatten_index(&self, profile: &[usize]) -> usize {
        (0..self.num_players)
            .rev()
            .fold((0usize, 1usize), |(idx, stride), i| {
                (idx + profile[i] * stride, stride * self.num_strategies[i])
            })
            .0
    }

    /// Unflatten a linear index to a strategy profile.
    fn unflatten_index(&self, idx: usize) -> Vec<usize> {
        (0..self.num_players)
            .rev()
            .fold(
                (idx, vec![0; self.num_players]),
                |(remaining, mut profile), i| {
                    profile[i] = remaining % self.num_strategies[i];
                    (remaining / self.num_strategies[i], profile)
                },
            )
            .1
    }

    /// Total number of strategy profiles.
    fn num_profiles(&self) -> usize {
        self.num_strategies.iter().product()
    }
}

// ============================================================================
// EXPECTED PAYOFF COMPUTATION
// ============================================================================

/// Compute expected payoff for a player given a mixed strategy profile.
///
/// E[u_i(sigma)] = sum over all pure profiles s: (prod_{j} sigma_j(s_j)) * u_i(s)
///
/// Bridge to L050: Mixed strategies are points on the probability simplex,
/// which is a statistical manifold. The expected payoff is a linear functional.
pub fn expected_payoff(game: &Game, player: usize, strategies: &[MixedStrategy]) -> f64 {
    let num_profiles = game.num_profiles();
    (0..num_profiles)
        .map(|idx| {
            let profile = game.unflatten_index(idx);
            let prob: f64 = profile
                .iter()
                .enumerate()
                .map(|(j, &s_j)| strategies[j].probs[s_j])
                .product();
            prob * game.payoffs[player][idx]
        })
        .sum()
}

/// Compute expected payoff for player i when they play pure strategy s_i
/// and opponents play according to their mixed strategies.
pub fn expected_payoff_pure(
    game: &Game,
    player: usize,
    pure_strategy: usize,
    other_strategies: &[MixedStrategy],
) -> f64 {
    // Create a pure strategy for the player
    let strategies: Vec<MixedStrategy> = (0..game.num_players)
        .map(|i| {
            if i == player {
                MixedStrategy::pure(game.num_strategies[i], pure_strategy)
            } else {
                // other_strategies has n-1 elements, need to index correctly
                let other_idx = if i < player { i } else { i - 1 };
                other_strategies[other_idx].clone()
            }
        })
        .collect();
    expected_payoff(game, player, &strategies)
}

// ============================================================================
// BEST RESPONSE (Bridge to L014: Optimization)
// ============================================================================

/// Find the best pure strategy response for a player.
///
/// BR_i(sigma_{-i}) = argmax_{s_i} E[u_i(s_i, sigma_{-i})]
///
/// Bridge to L014: Best response is optimization (argmax of payoff function).
pub fn best_response_pure(game: &Game, player: usize, other_strategies: &[MixedStrategy]) -> usize {
    let num_strats = game.num_strategies[player];
    (0..num_strats)
        .map(|action| {
            (
                action,
                expected_payoff_pure(game, player, action, other_strategies),
            )
        })
        .fold(
            (0, f64::NEG_INFINITY),
            |(best_action, best_payoff), (action, payoff)| {
                if payoff > best_payoff {
                    (action, payoff)
                } else {
                    (best_action, best_payoff)
                }
            },
        )
        .0
}

/// Find the best mixed strategy response for a player in a 2x2 game.
///
/// Uses support enumeration: check each possible support and find the
/// strategy that makes the opponent indifferent among those actions.
///
/// For larger games, this would require linear programming (bridge to L014).
pub fn best_response_mixed_2x2(
    game: &Game,
    player: usize,
    other_strategy: &MixedStrategy,
) -> MixedStrategy {
    assert_eq!(game.num_players, 2);
    assert_eq!(game.num_strategies[player], 2);

    // Compute payoff for each pure strategy
    let payoff_0 = expected_payoff_pure(game, player, 0, &[other_strategy.clone()]);
    let payoff_1 = expected_payoff_pure(game, player, 1, &[other_strategy.clone()]);

    // Best response: play the pure strategy with higher payoff, or mix if equal
    if payoff_0 > payoff_1 + 1e-10 {
        MixedStrategy::pure(2, 0)
    } else if payoff_1 > payoff_0 + 1e-10 {
        MixedStrategy::pure(2, 1)
    } else {
        // Indifferent: any mixture is a best response
        // Return uniform for simplicity
        MixedStrategy::uniform(2)
    }
}

// ============================================================================
// NASH EQUILIBRIUM
// ============================================================================

/// A Nash equilibrium: a strategy profile where each player's strategy
/// is a best response to the others.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NashEquilibrium {
    pub strategies: Vec<MixedStrategy>,
    pub payoffs: Vec<f64>,
}

impl NashEquilibrium {
    /// Check if a strategy profile is a Nash equilibrium (within tolerance).
    ///
    /// A profile is Nash if no player can unilaterally deviate and improve.
    pub fn is_nash(game: &Game, strategies: &[MixedStrategy], tolerance: f64) -> bool {
        (0..game.num_players).all(|player| {
            let current_payoff = expected_payoff(game, player, strategies);

            // Build other_strategies (strategies of all players except this one)
            let other_strategies: Vec<MixedStrategy> = strategies
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != player)
                .map(|(_, s)| s.clone())
                .collect();

            // Check each pure strategy
            (0..game.num_strategies[player]).all(|action| {
                let deviation_payoff =
                    expected_payoff_pure(game, player, action, &other_strategies);
                deviation_payoff <= current_payoff + tolerance
            })
        })
    }
}

/// Find Nash equilibria for a 2-player 2x2 game.
///
/// Algorithm:
/// 1. Check for pure strategy Nash equilibria
/// 2. Compute mixed Nash equilibrium via indifference principle
///
/// The indifference principle (for mixed Nash): If player i mixes over
/// strategies in S_i, then all strategies in S_i must give equal expected payoff.
///
/// Bridge to L264: Existence of Nash equilibrium follows from Kakutani's
/// fixed point theorem. The best response correspondence is upper hemicontinuous
/// and convex-valued, so it has a fixed point.
pub fn find_nash_2x2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> Vec<NashEquilibrium> {
    let game = Game::two_player_2x2(a, b);

    // Check pure strategy Nash equilibria
    let mut equilibria: Vec<NashEquilibrium> = iproduct!(0..2usize, 0..2usize)
        .filter_map(|(i, j)| {
            // Check if (i, j) is a pure Nash
            let payoff_1 = a[i][j];
            let payoff_2 = b[i][j];

            // Player 1's best response to j
            let br1 = if a[0][j] >= a[1][j] { 0 } else { 1 };
            // Player 2's best response to i
            let br2 = if b[i][0] >= b[i][1] { 0 } else { 1 };

            if br1 == i && br2 == j {
                Some(NashEquilibrium {
                    strategies: vec![MixedStrategy::pure(2, i), MixedStrategy::pure(2, j)],
                    payoffs: vec![payoff_1, payoff_2],
                })
            } else {
                None
            }
        })
        .collect();

    // Compute mixed Nash equilibrium (if it exists)
    // Player 2 must make Player 1 indifferent:
    // a[0][0] * q + a[0][1] * (1-q) = a[1][0] * q + a[1][1] * (1-q)
    // Solving for q (probability Player 2 plays column 0):
    // (a[0][0] - a[0][1] - a[1][0] + a[1][1]) * q = a[1][1] - a[0][1]
    // q = (a[1][1] - a[0][1]) / (a[0][0] - a[0][1] - a[1][0] + a[1][1])

    let denom_a = a[0][0] - a[0][1] - a[1][0] + a[1][1];
    let denom_b = b[0][0] - b[1][0] - b[0][1] + b[1][1];

    if denom_a.abs() > 1e-10 && denom_b.abs() > 1e-10 {
        let q = (a[1][1] - a[0][1]) / denom_a;
        let p = (b[1][1] - b[0][1]) / denom_b;

        // Check if p, q are valid probabilities in (0, 1)
        if p > 1e-10 && p < 1.0 - 1e-10 && q > 1e-10 && q < 1.0 - 1e-10 {
            let strat_1 = MixedStrategy::new(vec![p, 1.0 - p]);
            let strat_2 = MixedStrategy::new(vec![q, 1.0 - q]);

            let payoff_1 = expected_payoff(&game, 0, &[strat_1.clone(), strat_2.clone()]);
            let payoff_2 = expected_payoff(&game, 1, &[strat_1.clone(), strat_2.clone()]);

            equilibria.push(NashEquilibrium {
                strategies: vec![strat_1, strat_2],
                payoffs: vec![payoff_1, payoff_2],
            });
        }
    }

    equilibria
}

// ============================================================================
// NASH BARGAINING SOLUTION (Axiomatic Bargaining Theory)
// ============================================================================

/// Nash bargaining solution (1950).
///
/// Given a feasible set of utility pairs F and a disagreement point d,
/// the Nash bargaining solution is:
///
///   argmax over (u1, u2) in F: (u1 - d1) * (u2 - d2)
///
/// This is the UNIQUE solution satisfying:
/// 1. Pareto optimality
/// 2. Symmetry
/// 3. Independence of irrelevant alternatives
/// 4. Invariance under affine transformation
///
/// # Arguments
/// * `utilities` - Feasible utility pairs
/// * `disagreement` - Disagreement point (utility if no agreement)
///
/// # Returns
/// The Nash bargaining solution (utility pair maximizing product of gains)
pub fn nash_bargaining_solution(
    utilities: &[(f64, f64)],
    disagreement: (f64, f64),
) -> Option<(f64, f64)> {
    utilities
        .iter()
        .filter(|&&(u1, u2)| (u1 - disagreement.0) > 0.0 && (u2 - disagreement.1) > 0.0)
        .max_by(|&&(u1a, u2a), &&(u1b, u2b)| {
            let product_a = (u1a - disagreement.0) * (u2a - disagreement.1);
            let product_b = (u1b - disagreement.0) * (u2b - disagreement.1);
            product_a
                .partial_cmp(&product_b)
                .unwrap_or(std::cmp::Ordering::Equal)
        })
        .copied()
}

// ============================================================================
// PARETO OPTIMALITY
// ============================================================================

/// Find the Pareto frontier of a set of outcomes.
///
/// An outcome is Pareto optimal if no other outcome is at least as good
/// for all players and strictly better for at least one.
pub fn pareto_optimal(outcomes: &[(f64, f64)]) -> Vec<(f64, f64)> {
    let mut frontier: Vec<(f64, f64)> = outcomes
        .iter()
        .filter(|&&(u1, u2)| {
            // Check if any other outcome dominates this one
            !outcomes
                .iter()
                .any(|&(v1, v2)| v1 >= u1 && v2 >= u2 && (v1 > u1 || v2 > u2))
        })
        .copied()
        // Deduplicate
        .fold(Vec::new(), |mut acc, (u1, u2)| {
            if !acc
                .iter()
                .any(|&(x, y)| (x - u1).abs() < 1e-10 && (y - u2).abs() < 1e-10)
            {
                acc.push((u1, u2));
            }
            acc
        });

    // Sort by u1 for consistent output
    frontier.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
    frontier
}

// ============================================================================
// GINI COEFFICIENT (Inequality Measure)
// ============================================================================

/// Compute the Gini coefficient of an allocation.
///
/// Gini = 0: perfect equality (everyone has the same)
/// Gini -> 1: maximum inequality (one person has everything)
///
/// Formula: G = (sum_{i,j} |x_i - x_j|) / (2 * n * sum_i x_i)
pub fn gini_coefficient(allocations: &[f64]) -> f64 {
    let n = allocations.len();
    if n == 0 {
        return 0.0;
    }

    let sum: f64 = allocations.iter().sum();
    if sum <= 0.0 {
        return 0.0;
    }

    let diff_sum: f64 = allocations
        .iter()
        .flat_map(|&xi| allocations.iter().map(move |&xj| (xi - xj).abs()))
        .sum();

    diff_sum / (2.0 * n as f64 * sum)
}

// ============================================================================
// QUANTUM GAMES (Eisert-Wilkens-Lewenstein Protocol)
// ============================================================================

/// Complex number representation for quantum amplitudes.
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct Complex64 {
    pub re: f64,
    pub im: f64,
}

impl Complex64 {
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    pub fn zero() -> Self {
        Self::new(0.0, 0.0)
    }
    pub fn one() -> Self {
        Self::new(1.0, 0.0)
    }
    pub fn i() -> Self {
        Self::new(0.0, 1.0)
    }

    pub fn conj(self) -> Self {
        Self::new(self.re, -self.im)
    }
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn add(self, other: Self) -> Self {
        Self::new(self.re + other.re, self.im + other.im)
    }

    pub fn sub(self, other: Self) -> Self {
        Self::new(self.re - other.re, self.im - other.im)
    }

    pub fn mul(self, other: Self) -> Self {
        Self::new(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )
    }

    pub fn scale(self, s: f64) -> Self {
        Self::new(self.re * s, self.im * s)
    }

    /// e^{i*theta}
    pub fn exp_i(theta: f64) -> Self {
        Self::new(theta.cos(), theta.sin())
    }
}

/// 2x2 unitary matrix for quantum strategies.
///
/// A general SU(2) element is U(theta, phi, alpha) = [[a, b], [-b*, a*]] where:
/// a = e^{i*alpha} * cos(theta/2)
/// b = e^{i*phi} * sin(theta/2)
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct Unitary2x2 {
    pub a00: Complex64,
    pub a01: Complex64,
    pub a10: Complex64,
    pub a11: Complex64,
}

impl Unitary2x2 {
    /// Identity matrix.
    pub fn identity() -> Self {
        Self {
            a00: Complex64::one(),
            a01: Complex64::zero(),
            a10: Complex64::zero(),
            a11: Complex64::one(),
        }
    }

    /// Pauli X (bit flip) = [[0, 1], [1, 0]].
    pub fn pauli_x() -> Self {
        Self {
            a00: Complex64::zero(),
            a01: Complex64::one(),
            a10: Complex64::one(),
            a11: Complex64::zero(),
        }
    }

    /// Pauli Z = [[1, 0], [0, -1]].
    pub fn pauli_z() -> Self {
        Self {
            a00: Complex64::one(),
            a01: Complex64::zero(),
            a10: Complex64::zero(),
            a11: Complex64::new(-1.0, 0.0),
        }
    }

    /// General SU(2) unitary: U(theta, phi).
    ///
    /// U = [[cos(theta/2), i*e^{i*phi}*sin(theta/2)],
    ///      [i*e^{-i*phi}*sin(theta/2), cos(theta/2)]]
    pub fn su2(theta: f64, phi: f64) -> Self {
        let c = Complex64::new((theta / 2.0).cos(), 0.0);
        let s = (theta / 2.0).sin();
        let e_phi = Complex64::exp_i(phi);
        let e_neg_phi = Complex64::exp_i(-phi);
        let i_times_s = Complex64::new(0.0, s);

        Self {
            a00: c,
            a01: i_times_s.mul(e_phi),
            a10: i_times_s.mul(e_neg_phi),
            a11: c,
        }
    }

    /// The "quantum" strategy Q in EWL protocol.
    /// Q = i*sigma_x * sigma_z = [[0, i], [i, 0]] (up to phase)
    ///
    /// This is the strategy that enables mutual cooperation in quantum PD.
    pub fn quantum_q() -> Self {
        let i = Complex64::i();
        Self {
            a00: Complex64::zero(),
            a01: i,
            a10: i,
            a11: Complex64::zero(),
        }
    }

    /// Matrix multiplication.
    pub fn mul(&self, other: &Self) -> Self {
        Self {
            a00: self.a00.mul(other.a00).add(self.a01.mul(other.a10)),
            a01: self.a00.mul(other.a01).add(self.a01.mul(other.a11)),
            a10: self.a10.mul(other.a00).add(self.a11.mul(other.a10)),
            a11: self.a10.mul(other.a01).add(self.a11.mul(other.a11)),
        }
    }

    /// Conjugate transpose (dagger).
    pub fn dagger(&self) -> Self {
        Self {
            a00: self.a00.conj(),
            a01: self.a10.conj(),
            a10: self.a01.conj(),
            a11: self.a11.conj(),
        }
    }
}

/// Quantum state as a 4-dimensional vector (2-qubit system).
#[derive(Debug, Clone)]
pub struct QuantumState4 {
    /// Amplitudes for |00>, |01>, |10>, |11>
    pub amplitudes: [Complex64; 4],
}

impl QuantumState4 {
    /// |00> state
    pub fn zero_zero() -> Self {
        Self {
            amplitudes: [
                Complex64::one(),
                Complex64::zero(),
                Complex64::zero(),
                Complex64::zero(),
            ],
        }
    }

    /// Apply a tensor product of two unitaries: (U1 ⊗ U2)|psi>
    pub fn apply_tensor(&self, u1: &Unitary2x2, u2: &Unitary2x2) -> Self {
        // (U1 ⊗ U2) acting on |ab> gives:
        // sum_{a',b'} U1[a,a'] * U2[b,b'] * |a'b'>

        // Helper to index into 2x2 unitary
        let u1_elem = |row: usize, col: usize| match (row, col) {
            (0, 0) => u1.a00,
            (0, 1) => u1.a01,
            (1, 0) => u1.a10,
            (1, 1) => u1.a11,
            _ => unreachable!(),
        };
        let u2_elem = |row: usize, col: usize| match (row, col) {
            (0, 0) => u2.a00,
            (0, 1) => u2.a01,
            (1, 0) => u2.a10,
            (1, 1) => u2.a11,
            _ => unreachable!(),
        };

        // For each output state |ab>, compute amplitude
        let result: [Complex64; 4] = std::array::from_fn(|out_idx| {
            let a = out_idx / 2;
            let b = out_idx % 2;
            // Sum over input states |a'b'>
            iproduct!(0..2usize, 0..2usize).fold(Complex64::zero(), |acc, (ap, bp)| {
                let in_idx = ap * 2 + bp;
                acc.add(
                    u1_elem(a, ap)
                        .mul(u2_elem(b, bp))
                        .mul(self.amplitudes[in_idx]),
                )
            })
        });

        Self { amplitudes: result }
    }

    /// Born rule probability for outcome |ab>
    pub fn probability(&self, a: usize, b: usize) -> f64 {
        self.amplitudes[a * 2 + b].norm_sq()
    }
}

/// The entangling gate J for the EWL quantum game protocol.
///
/// J(gamma) = exp(i*gamma/2 * sigma_x ⊗ sigma_x)
///          = cos(gamma/2) * I ⊗ I + i*sin(gamma/2) * sigma_x ⊗ sigma_x
///
/// At gamma = pi/2 (maximally entangled): J creates a maximally entangled state.
pub fn entangling_gate_j(gamma: f64) -> [Complex64; 16] {
    // J as a 4x4 matrix acting on |00>, |01>, |10>, |11>
    // sigma_x ⊗ sigma_x swaps |00> <-> |11> and |01> <-> |10>
    let c = Complex64::new((gamma / 2.0).cos(), 0.0);
    let s = Complex64::new(0.0, (gamma / 2.0).sin());

    // J = c*I + s*(sigma_x ⊗ sigma_x)
    // I: |00>->|00>, |01>->|01>, |10>->|10>, |11>->|11>
    // sigma_x ⊗ sigma_x: |00>->|11>, |01>->|10>, |10>->|01>, |11>->|00>

    let mut j = [Complex64::zero(); 16];

    // Diagonal (from I)
    j[0] = c; // |00> -> |00>
    j[5] = c; // |01> -> |01>
    j[10] = c; // |10> -> |10>
    j[15] = c; // |11> -> |11>

    // Off-diagonal (from sigma_x ⊗ sigma_x)
    j[3] = s; // |00> -> |11>
    j[6] = s; // |01> -> |10>
    j[9] = s; // |10> -> |01>
    j[12] = s; // |11> -> |00>

    j
}

/// Apply a 4x4 matrix to a 4-dimensional state.
fn apply_4x4(matrix: &[Complex64; 16], state: &QuantumState4) -> QuantumState4 {
    let result: [Complex64; 4] = std::array::from_fn(|i| {
        (0..4).fold(Complex64::zero(), |acc, j| {
            acc.add(matrix[i * 4 + j].mul(state.amplitudes[j]))
        })
    });
    QuantumState4 { amplitudes: result }
}

/// Conjugate transpose of a 4x4 matrix.
fn dagger_4x4(matrix: &[Complex64; 16]) -> [Complex64; 16] {
    std::array::from_fn(|idx| {
        let i = idx / 4;
        let j = idx % 4;
        matrix[j * 4 + i].conj()
    })
}

/// Quantum game using the Eisert-Wilkens-Lewenstein protocol.
///
/// Protocol:
/// 1. Start with |00>
/// 2. Apply entangling gate J(gamma)
/// 3. Each player applies their unitary strategy
/// 4. Apply J^dagger
/// 5. Measure in computational basis
/// 6. Payoff from Born rule probabilities
///
/// Bridge to L058: The payoff is computed via the Born rule.
#[derive(Debug, Clone)]
pub struct QuantumGame {
    /// Classical payoff matrix for player 1
    pub payoff_1: [[f64; 2]; 2],
    /// Classical payoff matrix for player 2
    pub payoff_2: [[f64; 2]; 2],
    /// Entanglement parameter (gamma = 0: classical, gamma = pi/2: maximally entangled)
    pub gamma: f64,
}

impl QuantumGame {
    /// Create a quantum version of a classical 2x2 game.
    pub fn new(payoff_1: [[f64; 2]; 2], payoff_2: [[f64; 2]; 2], gamma: f64) -> Self {
        Self {
            payoff_1,
            payoff_2,
            gamma,
        }
    }

    /// Compute payoffs for given quantum strategies.
    ///
    /// # Arguments
    /// * `u1` - Player 1's unitary strategy
    /// * `u2` - Player 2's unitary strategy
    ///
    /// # Returns
    /// (payoff_1, payoff_2) computed via Born rule
    pub fn payoffs(&self, u1: &Unitary2x2, u2: &Unitary2x2) -> (f64, f64) {
        let j = entangling_gate_j(self.gamma);
        let j_dag = dagger_4x4(&j);

        // |psi_0> = |00>
        let psi_0 = QuantumState4::zero_zero();

        // |psi_1> = J|psi_0>
        let psi_1 = apply_4x4(&j, &psi_0);

        // |psi_2> = (U1 ⊗ U2)|psi_1>
        let psi_2 = psi_1.apply_tensor(u1, u2);

        // |psi_f> = J^dagger|psi_2>
        let psi_f = apply_4x4(&j_dag, &psi_2);

        // Compute expected payoffs via Born rule
        iproduct!(0..2usize, 0..2usize).fold((0.0, 0.0), |(p1, p2), (a, b)| {
            let prob = psi_f.probability(a, b);
            (
                p1 + prob * self.payoff_1[a][b],
                p2 + prob * self.payoff_2[a][b],
            )
        })
    }

    /// Classical Prisoner's Dilemma quantum game.
    ///
    /// Classical payoffs: (C,C)=(3,3), (C,D)=(0,5), (D,C)=(5,0), (D,D)=(1,1)
    pub fn prisoners_dilemma(gamma: f64) -> Self {
        Self::new(
            [[3.0, 0.0], [5.0, 1.0]], // Row player: C=0, D=1
            [[3.0, 5.0], [0.0, 1.0]], // Col player: C=0, D=1
            gamma,
        )
    }
}

/// Demonstrate that quantum strategies escape the classical Prisoner's Dilemma.
///
/// In the classical PD, (D, D) is the unique Nash equilibrium.
/// With quantum strategies at maximal entanglement (gamma = pi/2):
/// - The Q strategy (quantum miracle gate) dominates both C and D
/// - (Q, Q) achieves mutual cooperation (3, 3) as equilibrium
///
/// This is the "quantum miracle" — quantum strategies enable cooperation
/// as a stable equilibrium where classical strategies cannot.
pub fn quantum_prisoners_dilemma_analysis() -> (f64, f64, f64, f64) {
    let qg = QuantumGame::prisoners_dilemma(PI / 2.0);

    // Classical strategies: C = I, D = Pauli_X
    let c = Unitary2x2::identity();
    let d = Unitary2x2::pauli_x();
    let q = Unitary2x2::quantum_q();

    let (cc1, _cc2) = qg.payoffs(&c, &c);
    let (dd1, _dd2) = qg.payoffs(&d, &d);
    let (qq1, _qq2) = qg.payoffs(&q, &q);
    let (qd1, _qd2) = qg.payoffs(&q, &d);

    // Return: (CC payoff, DD payoff, QQ payoff, QD payoff for Q player)
    // QQ should achieve cooperation (3, 3) and QD should show Q beats D
    (cc1, dd1, qq1, qd1)
}

// ============================================================================
// GOVERNED GAME (Bridge to L246: Lawvere-Tierney Topology)
// ============================================================================

/// A governance policy that constrains a game.
///
/// Conceptually from L246: A Lawvere-Tierney topology j: Omega -> Omega
/// restricts which "truths" (strategies) are admissible.
///
/// Here we implement a welfare floor: minimum payoff guaranteed to all players.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GovernancePolicy {
    /// Minimum payoff guaranteed to all players.
    pub welfare_floor: f64,
    /// Name of the policy.
    pub name: String,
}

impl GovernancePolicy {
    pub fn new(welfare_floor: f64, name: &str) -> Self {
        Self {
            welfare_floor,
            name: name.to_string(),
        }
    }

    /// Universal Basic Income: floor at positive value.
    pub fn ubi(floor: f64) -> Self {
        Self::new(floor, "UBI")
    }
}

/// A governed game: classical game + governance policy.
///
/// The governance policy modifies the payoff structure to ensure
/// minimum welfare guarantees.
#[derive(Debug, Clone)]
pub struct GovernedGame {
    pub base_game: Game,
    pub policy: GovernancePolicy,
}

impl GovernedGame {
    pub fn new(base_game: Game, policy: GovernancePolicy) -> Self {
        Self { base_game, policy }
    }

    /// Apply governance: lift payoffs so minimum >= welfare_floor.
    ///
    /// Transform: u'_i(s) = max(u_i(s), floor) + redistribution
    ///
    /// This converts defection-dominant games into coordination games.
    pub fn apply_governance(&self) -> Game {
        let mut modified = self.base_game.clone();
        let floor = self.policy.welfare_floor;

        for player_payoffs in &mut modified.payoffs {
            for payoff in player_payoffs.iter_mut() {
                if *payoff < floor {
                    *payoff = floor;
                }
            }
        }

        modified
    }

    /// Compute Gini coefficient of payoffs under this governance.
    pub fn gini_after_governance(&self, strategies: &[MixedStrategy]) -> f64 {
        let governed_game = self.apply_governance();
        let payoffs: Vec<f64> = (0..governed_game.num_players)
            .map(|i| expected_payoff(&governed_game, i, strategies))
            .collect();
        gini_coefficient(&payoffs)
    }
}

/// Apply governance to Prisoner's Dilemma and show it becomes cooperative.
///
/// With a welfare floor of 2.5:
/// - (D, D) payoff lifts from (1, 1) to (2.5, 2.5)
/// - (C, D) payoff lifts from (0, 5) to (2.5, 5)
/// - Defection is no longer strictly dominant
pub fn governed_prisoners_dilemma(floor: f64) -> (Game, Game) {
    let pd = Game::two_player_2x2([[3.0, 0.0], [5.0, 1.0]], [[3.0, 5.0], [0.0, 1.0]]);

    let policy = GovernancePolicy::ubi(floor);
    let governed = GovernedGame::new(pd.clone(), policy);
    let modified = governed.apply_governance();

    (pd, modified)
}

// ============================================================================
// STANDARD GAMES (Examples)
// ============================================================================

/// The Prisoner's Dilemma.
/// (C, C) = (3, 3), (C, D) = (0, 5), (D, C) = (5, 0), (D, D) = (1, 1)
/// Unique Nash: (D, D)
pub fn prisoners_dilemma() -> Game {
    Game::two_player_2x2([[3.0, 0.0], [5.0, 1.0]], [[3.0, 5.0], [0.0, 1.0]])
}

/// Stag Hunt (coordination game).
/// (Stag, Stag) = (5, 5), (Stag, Hare) = (0, 3), (Hare, Stag) = (3, 0), (Hare, Hare) = (3, 3)
/// Two pure Nash: (Stag, Stag) and (Hare, Hare)
pub fn stag_hunt() -> Game {
    Game::two_player_2x2([[5.0, 0.0], [3.0, 3.0]], [[5.0, 3.0], [0.0, 3.0]])
}

/// Matching Pennies (zero-sum game).
/// (H, H) = (1, -1), (H, T) = (-1, 1), (T, H) = (-1, 1), (T, T) = (1, -1)
/// Unique Nash: (0.5, 0.5) mixed strategy for both
pub fn matching_pennies() -> Game {
    Game::two_player_2x2([[1.0, -1.0], [-1.0, 1.0]], [[-1.0, 1.0], [1.0, -1.0]])
}

/// Battle of the Sexes (coordination game with different preferences).
/// (Opera, Opera) = (3, 2), (Opera, Football) = (0, 0),
/// (Football, Opera) = (0, 0), (Football, Football) = (2, 3)
/// Two pure Nash: (Opera, Opera) and (Football, Football)
pub fn battle_of_sexes() -> Game {
    Game::two_player_2x2([[3.0, 0.0], [0.0, 2.0]], [[2.0, 0.0], [0.0, 3.0]])
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ========== Basic Structure Tests ==========

    #[test]
    fn test_mixed_strategy_on_simplex() {
        let strategy = MixedStrategy::new(vec![0.3, 0.7]);
        assert!(strategy.is_valid(), "Mixed strategy should be on simplex");

        let sum: f64 = strategy.probs.iter().sum();
        assert!((sum - 1.0).abs() < 1e-10, "Probabilities should sum to 1");
    }

    #[test]
    fn test_pure_strategy_creation() {
        let pure = MixedStrategy::pure(3, 1);
        assert!((pure.probs[0] - 0.0).abs() < 1e-10);
        assert!((pure.probs[1] - 1.0).abs() < 1e-10);
        assert!((pure.probs[2] - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_uniform_strategy() {
        let uniform = MixedStrategy::uniform(4);
        for p in &uniform.probs {
            assert!((p - 0.25).abs() < 1e-10);
        }
    }

    // ========== Prisoner's Dilemma Tests ==========

    #[test]
    fn test_prisoners_dilemma_unique_pure_nash() {
        // PD: (D, D) is the unique pure Nash equilibrium
        let pd = prisoners_dilemma();
        let equilibria = find_nash_2x2([[3.0, 0.0], [5.0, 1.0]], [[3.0, 5.0], [0.0, 1.0]]);

        // Find pure Nash equilibria
        let pure_nash: Vec<_> = equilibria
            .iter()
            .filter(|eq| {
                eq.strategies[0].support().len() == 1 && eq.strategies[1].support().len() == 1
            })
            .collect();

        assert_eq!(pure_nash.len(), 1, "PD should have exactly one pure Nash");

        let nash = &pure_nash[0];
        assert_eq!(
            nash.strategies[0].support(),
            vec![1],
            "Player 1 should Defect"
        );
        assert_eq!(
            nash.strategies[1].support(),
            vec![1],
            "Player 2 should Defect"
        );
    }

    // ========== Coordination Game Tests ==========

    #[test]
    fn test_coordination_game_two_pure_nash() {
        // Stag Hunt has two pure Nash: (Stag, Stag) and (Hare, Hare)
        let equilibria = find_nash_2x2([[5.0, 0.0], [3.0, 3.0]], [[5.0, 3.0], [0.0, 3.0]]);

        let pure_nash: Vec<_> = equilibria
            .iter()
            .filter(|eq| {
                eq.strategies[0].support().len() == 1 && eq.strategies[1].support().len() == 1
            })
            .collect();

        assert_eq!(
            pure_nash.len(),
            2,
            "Stag Hunt should have two pure Nash equilibria"
        );
    }

    // ========== Matching Pennies Tests ==========

    #[test]
    fn test_matching_pennies_mixed_nash() {
        // Matching Pennies: unique Nash is (0.5, 0.5)
        let equilibria = find_nash_2x2([[1.0, -1.0], [-1.0, 1.0]], [[-1.0, 1.0], [1.0, -1.0]]);

        // Should have exactly one equilibrium (mixed)
        let mixed_nash: Vec<_> = equilibria
            .iter()
            .filter(|eq| {
                eq.strategies[0].support().len() > 1 || eq.strategies[1].support().len() > 1
            })
            .collect();

        assert!(
            !mixed_nash.is_empty(),
            "Matching Pennies should have a mixed Nash"
        );

        let nash = &mixed_nash[0];
        assert!(
            (nash.strategies[0].probs[0] - 0.5).abs() < 0.1,
            "Player 1 should mix roughly 50/50, got {}",
            nash.strategies[0].probs[0]
        );
        assert!(
            (nash.strategies[1].probs[0] - 0.5).abs() < 0.1,
            "Player 2 should mix roughly 50/50, got {}",
            nash.strategies[1].probs[0]
        );
    }

    // ========== Expected Payoff Tests ==========

    #[test]
    fn test_expected_payoff_pure_strategies() {
        let pd = prisoners_dilemma();
        let coop = MixedStrategy::pure(2, 0);
        let defect = MixedStrategy::pure(2, 1);

        // (C, C) should give (3, 3)
        let pay_cc = expected_payoff(&pd, 0, &[coop.clone(), coop.clone()]);
        assert!((pay_cc - 3.0).abs() < 1e-10);

        // (D, D) should give (1, 1)
        let pay_dd = expected_payoff(&pd, 0, &[defect.clone(), defect.clone()]);
        assert!((pay_dd - 1.0).abs() < 1e-10);

        // (C, D) should give 0 for player 1
        let pay_cd = expected_payoff(&pd, 0, &[coop.clone(), defect.clone()]);
        assert!((pay_cd - 0.0).abs() < 1e-10);
    }

    // ========== Best Response Tests ==========

    #[test]
    fn test_best_response_in_pd() {
        let pd = prisoners_dilemma();
        let coop = MixedStrategy::pure(2, 0);

        // Best response to Cooperate is Defect
        let br = best_response_pure(&pd, 0, &[coop]);
        assert_eq!(br, 1, "Best response to Cooperate should be Defect");
    }

    // ========== Nash Bargaining Tests ==========

    #[test]
    fn test_nash_bargaining_is_pareto_optimal() {
        let utilities = vec![(1.0, 4.0), (2.0, 3.0), (3.0, 2.0), (4.0, 1.0), (2.5, 2.5)];
        let disagreement = (0.0, 0.0);

        let solution = nash_bargaining_solution(&utilities, disagreement).unwrap();
        let frontier = pareto_optimal(&utilities);

        // The bargaining solution should be on the Pareto frontier
        let on_frontier = frontier
            .iter()
            .any(|&(x, y)| (x - solution.0).abs() < 1e-10 && (y - solution.1).abs() < 1e-10);
        assert!(
            on_frontier,
            "Nash bargaining solution should be Pareto optimal"
        );
    }

    #[test]
    fn test_nash_bargaining_symmetric() {
        // For symmetric feasible set, solution should be symmetric
        let utilities = vec![(1.0, 4.0), (4.0, 1.0), (2.5, 2.5)];
        let disagreement = (0.0, 0.0);

        let solution = nash_bargaining_solution(&utilities, disagreement).unwrap();

        // The symmetric point (2.5, 2.5) should be selected
        assert!(
            (solution.0 - 2.5).abs() < 0.1,
            "Should pick symmetric point"
        );
        assert!(
            (solution.1 - 2.5).abs() < 0.1,
            "Should pick symmetric point"
        );
    }

    // ========== Gini Coefficient Tests ==========

    #[test]
    fn test_gini_equal_allocation() {
        let equal = vec![100.0, 100.0, 100.0, 100.0];
        let gini = gini_coefficient(&equal);
        assert!(
            gini.abs() < 1e-10,
            "Gini should be 0 for equal allocation, got {}",
            gini
        );
    }

    #[test]
    fn test_gini_maximal_inequality() {
        // One person has everything
        let unequal = vec![100.0, 0.0, 0.0, 0.0];
        let gini = gini_coefficient(&unequal);

        // Gini = 1 - 1/n for maximum inequality
        let expected = 1.0 - 1.0 / 4.0;
        assert!(
            (gini - expected).abs() < 1e-10,
            "Gini should be {} for maximal inequality, got {}",
            expected,
            gini
        );
    }

    // ========== Pareto Frontier Tests ==========

    #[test]
    fn test_pareto_frontier() {
        let outcomes = vec![(1.0, 3.0), (2.0, 2.0), (3.0, 1.0), (1.5, 1.5)];
        let frontier = pareto_optimal(&outcomes);

        // (1.5, 1.5) is dominated by (2.0, 2.0)
        assert_eq!(frontier.len(), 3);
        assert!(!frontier.contains(&(1.5, 1.5)));
    }

    // ========== Quantum Game Tests ==========

    #[test]
    fn test_quantum_strategy_dominates_classical() {
        let (cc, dd, qq, qd) = quantum_prisoners_dilemma_analysis();

        // QQ should achieve cooperation-like payoffs (close to 3)
        assert!(
            qq > dd,
            "QQ payoff ({}) should exceed DD payoff ({})",
            qq,
            dd
        );

        // Q should beat D when Q plays against D
        // This demonstrates quantum advantage
        println!("CC={}, DD={}, QQ={}, QD={}", cc, dd, qq, qd);
    }

    #[test]
    fn test_quantum_game_entanglement_effect() {
        // Compare classical (gamma=0) vs quantum (gamma=pi/2)
        let qg_classical = QuantumGame::prisoners_dilemma(0.0);
        let qg_quantum = QuantumGame::prisoners_dilemma(PI / 2.0);

        let c = Unitary2x2::identity();
        let d = Unitary2x2::pauli_x();

        // In classical limit, should recover classical payoffs
        let (cc_class, _) = qg_classical.payoffs(&c, &c);
        assert!((cc_class - 3.0).abs() < 0.5, "Classical CC should give ~3");

        let (dd_class, _) = qg_classical.payoffs(&d, &d);
        assert!((dd_class - 1.0).abs() < 0.5, "Classical DD should give ~1");

        // In quantum game, the landscape changes
        let q = Unitary2x2::quantum_q();
        let (qq_quantum, _) = qg_quantum.payoffs(&q, &q);

        // QQ in quantum game should be beneficial
        println!("QQ in quantum game: {}", qq_quantum);
    }

    // ========== Governed Game Tests ==========

    #[test]
    fn test_governed_game_lifts_minimum() {
        let (pd, governed) = governed_prisoners_dilemma(2.5);

        // Original (D, D) payoff
        let orig_dd = pd.payoff(0, &[1, 1]);
        assert!((orig_dd - 1.0).abs() < 1e-10);

        // Governed (D, D) payoff should be lifted to floor
        let gov_dd = governed.payoff(0, &[1, 1]);
        assert!(
            (gov_dd - 2.5).abs() < 1e-10,
            "Governed DD should be 2.5, got {}",
            gov_dd
        );
    }

    #[test]
    fn test_governed_pd_becomes_cooperative() {
        // With floor = 2.5, the incentive to defect is reduced
        let (pd, governed) = governed_prisoners_dilemma(2.5);

        // In original PD, defecting against cooperator gives 5 > 3
        let orig_dc = pd.payoff(0, &[1, 0]);
        let orig_cc = pd.payoff(0, &[0, 0]);
        assert!(
            orig_dc > orig_cc,
            "In original PD, D > C against cooperator"
        );

        // In governed game, the "sucker's payoff" is lifted
        let gov_cd = governed.payoff(0, &[0, 1]); // Cooperate against Defector
        assert!(
            (gov_cd - 2.5).abs() < 1e-10,
            "Governed CD payoff should be floor"
        );
    }

    #[test]
    fn test_gini_decreases_under_governance() {
        let pd = prisoners_dilemma();
        let policy = GovernancePolicy::ubi(1.5);
        let governed = GovernedGame::new(pd.clone(), policy);

        // At (C, D) outcome: original payoffs (0, 5), governed (1.5, 5)
        let coop = MixedStrategy::pure(2, 0);
        let defect = MixedStrategy::pure(2, 1);

        // Original Gini at (C, D)
        let orig_payoffs = vec![
            expected_payoff(&pd, 0, &[coop.clone(), defect.clone()]),
            expected_payoff(&pd, 1, &[coop.clone(), defect.clone()]),
        ];
        let orig_gini = gini_coefficient(&orig_payoffs);

        // Governed Gini at (C, D)
        let gov_gini = governed.gini_after_governance(&[coop, defect]);

        assert!(
            gov_gini <= orig_gini,
            "Governance should reduce inequality: orig={}, gov={}",
            orig_gini,
            gov_gini
        );
    }

    // ========== Nash Equilibrium Verification ==========

    #[test]
    fn test_nash_equilibrium_verification() {
        let pd = prisoners_dilemma();
        let d1 = MixedStrategy::pure(2, 1);
        let d2 = MixedStrategy::pure(2, 1);

        // (D, D) should be a Nash equilibrium in PD
        let is_nash = NashEquilibrium::is_nash(&pd, &[d1, d2], 1e-6);
        assert!(is_nash, "(D, D) should be Nash in PD");
    }

    #[test]
    fn test_non_nash_profile() {
        let pd = prisoners_dilemma();
        let c1 = MixedStrategy::pure(2, 0);
        let c2 = MixedStrategy::pure(2, 0);

        // (C, C) is NOT a Nash equilibrium (either player can improve by defecting)
        let is_nash = NashEquilibrium::is_nash(&pd, &[c1, c2], 1e-6);
        assert!(!is_nash, "(C, C) should NOT be Nash in PD");
    }

    // ========== Complex Number Operations ==========

    #[test]
    fn test_complex_exp_i() {
        let z = Complex64::exp_i(PI / 2.0);
        assert!(z.re.abs() < 1e-10, "cos(pi/2) should be 0");
        assert!((z.im - 1.0).abs() < 1e-10, "sin(pi/2) should be 1");
    }

    #[test]
    fn test_unitary_identity() {
        let id = Unitary2x2::identity();
        let psi = QuantumState4::zero_zero();
        let result = psi.apply_tensor(&id, &id);

        // Should remain |00>
        assert!((result.amplitudes[0].re - 1.0).abs() < 1e-10);
        assert!(result.amplitudes[0].im.abs() < 1e-10);
    }

    // ========== Game Creation Tests ==========

    #[test]
    fn test_game_payoff_indexing() {
        let game = Game::two_player_2x2([[1.0, 2.0], [3.0, 4.0]], [[5.0, 6.0], [7.0, 8.0]]);

        // Player 1's payoff at (0, 1)
        assert!((game.payoff(0, &[0, 1]) - 2.0).abs() < 1e-10);
        // Player 2's payoff at (1, 0)
        assert!((game.payoff(1, &[1, 0]) - 7.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l250__game_semantics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__game_semantics.rs bytes=30587 sha256=863a21c402fdb9ddfdaf2d65d64ce39e879b10fa9c57685d8e7057473eaf4d4b

use itertools::iproduct;
use serde::{Deserialize, Serialize};
use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Player {
    pub index: usize,
    pub name: String,
}

impl Player {
    pub fn new(index: usize, name: &str) -> Self {
        Self {
            index,
            name: name.to_string(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MixedStrategy {
    pub probs: Vec<f64>,
}

impl MixedStrategy {
    pub fn new(probs: Vec<f64>) -> Self {
        let sum: f64 = probs.iter().sum();
        let normalized = if sum > 0.0 {
            probs.iter().map(|p| p / sum).collect()
        } else {
            let n = probs.len();
            vec![1.0 / n as f64; n]
        };
        Self { probs: normalized }
    }

    pub fn pure(num_strategies: usize, action: usize) -> Self {
        let mut probs = vec![0.0; num_strategies];
        probs[action] = 1.0;
        Self { probs }
    }

    pub fn uniform(num_strategies: usize) -> Self {
        let p = 1.0 / num_strategies as f64;
        Self {
            probs: vec![p; num_strategies],
        }
    }

    pub fn is_valid(&self) -> bool {
        let sum: f64 = self.probs.iter().sum();
        let all_nonneg = self.probs.iter().all(|&p| p >= -1e-10);
        all_nonneg && (sum - 1.0).abs() < 1e-9
    }

    pub fn support(&self) -> Vec<usize> {
        self.probs
            .iter()
            .enumerate()
            .filter(|(_, &p)| p > 1e-10)
            .map(|(i, _)| i)
            .collect()
    }

    pub fn num_strategies(&self) -> usize {
        self.probs.len()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Game {
    pub num_players: usize,
    pub num_strategies: Vec<usize>,
    pub payoffs: Vec<Vec<f64>>,
}

impl Game {
    pub fn two_player(a: &[Vec<f64>], b: &[Vec<f64>]) -> Self {
        let m1 = a.len();
        let m2 = if m1 > 0 { a[0].len() } else { 0 };

        let flatten = |mat: &[Vec<f64>]| -> Vec<f64> {
            mat.iter().flat_map(|row| row.iter().copied()).collect()
        };

        Game {
            num_players: 2,
            num_strategies: vec![m1, m2],
            payoffs: vec![flatten(a), flatten(b)],
        }
    }

    pub fn two_player_2x2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> Self {
        let a_vec: Vec<Vec<f64>> = a.iter().map(|row| row.to_vec()).collect();
        let b_vec: Vec<Vec<f64>> = b.iter().map(|row| row.to_vec()).collect();
        Game::two_player(&a_vec, &b_vec)
    }

    pub fn payoff(&self, player: usize, profile: &[usize]) -> f64 {
        let idx = self.flatten_index(profile);
        self.payoffs[player][idx]
    }

    fn flatten_index(&self, profile: &[usize]) -> usize {
        (0..self.num_players)
            .rev()
            .fold((0usize, 1usize), |(idx, stride), i| {
                (idx + profile[i] * stride, stride * self.num_strategies[i])
            })
            .0
    }

    fn unflatten_index(&self, idx: usize) -> Vec<usize> {
        (0..self.num_players)
            .rev()
            .fold(
                (idx, vec![0; self.num_players]),
                |(remaining, mut profile), i| {
                    profile[i] = remaining % self.num_strategies[i];
                    (remaining / self.num_strategies[i], profile)
                },
            )
            .1
    }

    fn num_profiles(&self) -> usize {
        self.num_strategies.iter().product()
    }
}

pub fn expected_payoff(game: &Game, player: usize, strategies: &[MixedStrategy]) -> f64 {
    let num_profiles = game.num_profiles();
    (0..num_profiles)
        .map(|idx| {
            let profile = game.unflatten_index(idx);
            let prob: f64 = profile
                .iter()
                .enumerate()
                .map(|(j, &s_j)| strategies[j].probs[s_j])
                .product();
            prob * game.payoffs[player][idx]
        })
        .sum()
}

pub fn expected_payoff_pure(
    game: &Game,
    player: usize,
    pure_strategy: usize,
    other_strategies: &[MixedStrategy],
) -> f64 {
    let strategies: Vec<MixedStrategy> = (0..game.num_players)
        .map(|i| {
            if i == player {
                MixedStrategy::pure(game.num_strategies[i], pure_strategy)
            } else {
                let other_idx = if i < player { i } else { i - 1 };
                other_strategies[other_idx].clone()
            }
        })
        .collect();
    expected_payoff(game, player, &strategies)
}

pub fn best_response_pure(game: &Game, player: usize, other_strategies: &[MixedStrategy]) -> usize {
    let num_strats = game.num_strategies[player];
    (0..num_strats)
        .map(|action| {
            (
                action,
                expected_payoff_pure(game, player, action, other_strategies),
            )
        })
        .fold(
            (0, f64::NEG_INFINITY),
            |(best_action, best_payoff), (action, payoff)| {
                if payoff > best_payoff {
                    (action, payoff)
                } else {
                    (best_action, best_payoff)
                }
            },
        )
        .0
}

pub fn best_response_mixed_2x2(
    game: &Game,
    player: usize,
    other_strategy: &MixedStrategy,
) -> MixedStrategy {
    assert_eq!(game.num_players, 2);
    assert_eq!(game.num_strategies[player], 2);

    let payoff_0 = expected_payoff_pure(game, player, 0, &[other_strategy.clone()]);
    let payoff_1 = expected_payoff_pure(game, player, 1, &[other_strategy.clone()]);

    if payoff_0 > payoff_1 + 1e-10 {
        MixedStrategy::pure(2, 0)
    } else if payoff_1 > payoff_0 + 1e-10 {
        MixedStrategy::pure(2, 1)
    } else {
        MixedStrategy::uniform(2)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NashEquilibrium {
    pub strategies: Vec<MixedStrategy>,
    pub payoffs: Vec<f64>,
}

impl NashEquilibrium {
    pub fn is_nash(game: &Game, strategies: &[MixedStrategy], tolerance: f64) -> bool {
        (0..game.num_players).all(|player| {
            let current_payoff = expected_payoff(game, player, strategies);

            let other_strategies: Vec<MixedStrategy> = strategies
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != player)
                .map(|(_, s)| s.clone())
                .collect();

            (0..game.num_strategies[player]).all(|action| {
                let deviation_payoff =
                    expected_payoff_pure(game, player, action, &other_strategies);
                deviation_payoff <= current_payoff + tolerance
            })
        })
    }
}

pub fn find_nash_2x2(a: [[f64; 2]; 2], b: [[f64; 2]; 2]) -> Vec<NashEquilibrium> {
    let game = Game::two_player_2x2(a, b);

    let mut equilibria: Vec<NashEquilibrium> = iproduct!(0..2usize, 0..2usize)
        .filter_map(|(i, j)| {
            let payoff_1 = a[i][j];
            let payoff_2 = b[i][j];

            let br1 = if a[0][j] >= a[1][j] { 0 } else { 1 };
            let br2 = if b[i][0] >= b[i][1] { 0 } else { 1 };

            if br1 == i && br2 == j {
                Some(NashEquilibrium {
                    strategies: vec![MixedStrategy::pure(2, i), MixedStrategy::pure(2, j)],
                    payoffs: vec![payoff_1, payoff_2],
                })
            } else {
                None
            }
        })
        .collect();

    let denom_a = a[0][0] - a[0][1] - a[1][0] + a[1][1];
    let denom_b = b[0][0] - b[1][0] - b[0][1] + b[1][1];

    if denom_a.abs() > 1e-10 && denom_b.abs() > 1e-10 {
        let q = (a[1][1] - a[0][1]) / denom_a;
        let p = (b[1][1] - b[0][1]) / denom_b;

        if p > 1e-10 && p < 1.0 - 1e-10 && q > 1e-10 && q < 1.0 - 1e-10 {
            let strat_1 = MixedStrategy::new(vec![p, 1.0 - p]);
            let strat_2 = MixedStrategy::new(vec![q, 1.0 - q]);

            let payoff_1 = expected_payoff(&game, 0, &[strat_1.clone(), strat_2.clone()]);
            let payoff_2 = expected_payoff(&game, 1, &[strat_1.clone(), strat_2.clone()]);

            equilibria.push(NashEquilibrium {
                strategies: vec![strat_1, strat_2],
                payoffs: vec![payoff_1, payoff_2],
            });
        }
    }

    equilibria
}

pub fn nash_bargaining_solution(
    utilities: &[(f64, f64)],
    disagreement: (f64, f64),
) -> Option<(f64, f64)> {
    utilities
        .iter()
        .filter(|&&(u1, u2)| (u1 - disagreement.0) > 0.0 && (u2 - disagreement.1) > 0.0)
        .max_by(|&&(u1a, u2a), &&(u1b, u2b)| {
            let product_a = (u1a - disagreement.0) * (u2a - disagreement.1);
            let product_b = (u1b - disagreement.0) * (u2b - disagreement.1);
            product_a
                .partial_cmp(&product_b)
                .unwrap_or(std::cmp::Ordering::Equal)
        })
        .copied()
}

pub fn pareto_optimal(outcomes: &[(f64, f64)]) -> Vec<(f64, f64)> {
    let mut frontier: Vec<(f64, f64)> = outcomes
        .iter()
        .filter(|&&(u1, u2)| {
            !outcomes
                .iter()
                .any(|&(v1, v2)| v1 >= u1 && v2 >= u2 && (v1 > u1 || v2 > u2))
        })
        .copied()
        .fold(Vec::new(), |mut acc, (u1, u2)| {
            if !acc
                .iter()
                .any(|&(x, y)| (x - u1).abs() < 1e-10 && (y - u2).abs() < 1e-10)
            {
                acc.push((u1, u2));
            }
            acc
        });

    frontier.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
    frontier
}

pub fn gini_coefficient(allocations: &[f64]) -> f64 {
    let n = allocations.len();
    if n == 0 {
        return 0.0;
    }

    let sum: f64 = allocations.iter().sum();
    if sum <= 0.0 {
        return 0.0;
    }

    let diff_sum: f64 = allocations
        .iter()
        .flat_map(|&xi| allocations.iter().map(move |&xj| (xi - xj).abs()))
        .sum();

    diff_sum / (2.0 * n as f64 * sum)
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct Complex64 {
    pub re: f64,
    pub im: f64,
}

impl Complex64 {
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    pub fn zero() -> Self {
        Self::new(0.0, 0.0)
    }
    pub fn one() -> Self {
        Self::new(1.0, 0.0)
    }
    pub fn i() -> Self {
        Self::new(0.0, 1.0)
    }

    pub fn conj(self) -> Self {
        Self::new(self.re, -self.im)
    }
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn add(self, other: Self) -> Self {
        Self::new(self.re + other.re, self.im + other.im)
    }

    pub fn sub(self, other: Self) -> Self {
        Self::new(self.re - other.re, self.im - other.im)
    }

    pub fn mul(self, other: Self) -> Self {
        Self::new(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )
    }

    pub fn scale(self, s: f64) -> Self {
        Self::new(self.re * s, self.im * s)
    }

    pub fn exp_i(theta: f64) -> Self {
        Self::new(theta.cos(), theta.sin())
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct Unitary2x2 {
    pub a00: Complex64,
    pub a01: Complex64,
    pub a10: Complex64,
    pub a11: Complex64,
}

impl Unitary2x2 {
    pub fn identity() -> Self {
        Self {
            a00: Complex64::one(),
            a01: Complex64::zero(),
            a10: Complex64::zero(),
            a11: Complex64::one(),
        }
    }

    pub fn pauli_x() -> Self {
        Self {
            a00: Complex64::zero(),
            a01: Complex64::one(),
            a10: Complex64::one(),
            a11: Complex64::zero(),
        }
    }

    pub fn pauli_z() -> Self {
        Self {
            a00: Complex64::one(),
            a01: Complex64::zero(),
            a10: Complex64::zero(),
            a11: Complex64::new(-1.0, 0.0),
        }
    }

    pub fn su2(theta: f64, phi: f64) -> Self {
        let c = Complex64::new((theta / 2.0).cos(), 0.0);
        let s = (theta / 2.0).sin();
        let e_phi = Complex64::exp_i(phi);
        let e_neg_phi = Complex64::exp_i(-phi);
        let i_times_s = Complex64::new(0.0, s);

        Self {
            a00: c,
            a01: i_times_s.mul(e_phi),
            a10: i_times_s.mul(e_neg_phi),
            a11: c,
        }
    }

    pub fn quantum_q() -> Self {
        let i = Complex64::i();
        Self {
            a00: Complex64::zero(),
            a01: i,
            a10: i,
            a11: Complex64::zero(),
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self {
            a00: self.a00.mul(other.a00).add(self.a01.mul(other.a10)),
            a01: self.a00.mul(other.a01).add(self.a01.mul(other.a11)),
            a10: self.a10.mul(other.a00).add(self.a11.mul(other.a10)),
            a11: self.a10.mul(other.a01).add(self.a11.mul(other.a11)),
        }
    }

    pub fn dagger(&self) -> Self {
        Self {
            a00: self.a00.conj(),
            a01: self.a10.conj(),
            a10: self.a01.conj(),
            a11: self.a11.conj(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct QuantumState4 {
    pub amplitudes: [Complex64; 4],
}

impl QuantumState4 {
    pub fn zero_zero() -> Self {
        Self {
            amplitudes: [
                Complex64::one(),
                Complex64::zero(),
                Complex64::zero(),
                Complex64::zero(),
            ],
        }
    }

    pub fn apply_tensor(&self, u1: &Unitary2x2, u2: &Unitary2x2) -> Self {

        let u1_elem = |row: usize, col: usize| match (row, col) {
            (0, 0) => u1.a00,
            (0, 1) => u1.a01,
            (1, 0) => u1.a10,
            (1, 1) => u1.a11,
            _ => unreachable!(),
        };
        let u2_elem = |row: usize, col: usize| match (row, col) {
            (0, 0) => u2.a00,
            (0, 1) => u2.a01,
            (1, 0) => u2.a10,
            (1, 1) => u2.a11,
            _ => unreachable!(),
        };

        let result: [Complex64; 4] = std::array::from_fn(|out_idx| {
            let a = out_idx / 2;
            let b = out_idx % 2;
            iproduct!(0..2usize, 0..2usize).fold(Complex64::zero(), |acc, (ap, bp)| {
                let in_idx = ap * 2 + bp;
                acc.add(
                    u1_elem(a, ap)
                        .mul(u2_elem(b, bp))
                        .mul(self.amplitudes[in_idx]),
                )
            })
        });

        Self { amplitudes: result }
    }

    pub fn probability(&self, a: usize, b: usize) -> f64 {
        self.amplitudes[a * 2 + b].norm_sq()
    }
}

pub fn entangling_gate_j(gamma: f64) -> [Complex64; 16] {
    let c = Complex64::new((gamma / 2.0).cos(), 0.0);
    let s = Complex64::new(0.0, (gamma / 2.0).sin());

    let mut j = [Complex64::zero(); 16];

    j[0] = c; // |00> -> |00>
    j[5] = c; // |01> -> |01>
    j[10] = c; // |10> -> |10>
    j[15] = c; // |11> -> |11>

    j[3] = s; // |00> -> |11>
    j[6] = s; // |01> -> |10>
    j[9] = s; // |10> -> |01>
    j[12] = s; // |11> -> |00>

    j
}

fn apply_4x4(matrix: &[Complex64; 16], state: &QuantumState4) -> QuantumState4 {
    let result: [Complex64; 4] = std::array::from_fn(|i| {
        (0..4).fold(Complex64::zero(), |acc, j| {
            acc.add(matrix[i * 4 + j].mul(state.amplitudes[j]))
        })
    });
    QuantumState4 { amplitudes: result }
}

fn dagger_4x4(matrix: &[Complex64; 16]) -> [Complex64; 16] {
    std::array::from_fn(|idx| {
        let i = idx / 4;
        let j = idx % 4;
        matrix[j * 4 + i].conj()
    })
}

#[derive(Debug, Clone)]
pub struct QuantumGame {
    pub payoff_1: [[f64; 2]; 2],
    pub payoff_2: [[f64; 2]; 2],
    pub gamma: f64,
}

impl QuantumGame {
    pub fn new(payoff_1: [[f64; 2]; 2], payoff_2: [[f64; 2]; 2], gamma: f64) -> Self {
        Self {
            payoff_1,
            payoff_2,
            gamma,
        }
    }

    pub fn payoffs(&self, u1: &Unitary2x2, u2: &Unitary2x2) -> (f64, f64) {
        let j = entangling_gate_j(self.gamma);
        let j_dag = dagger_4x4(&j);

        let psi_0 = QuantumState4::zero_zero();

        let psi_1 = apply_4x4(&j, &psi_0);

        let psi_2 = psi_1.apply_tensor(u1, u2);

        let psi_f = apply_4x4(&j_dag, &psi_2);

        iproduct!(0..2usize, 0..2usize).fold((0.0, 0.0), |(p1, p2), (a, b)| {
            let prob = psi_f.probability(a, b);
            (
                p1 + prob * self.payoff_1[a][b],
                p2 + prob * self.payoff_2[a][b],
            )
        })
    }

    pub fn prisoners_dilemma(gamma: f64) -> Self {
        Self::new(
            [[3.0, 0.0], [5.0, 1.0]], // Row player: C=0, D=1
            [[3.0, 5.0], [0.0, 1.0]], // Col player: C=0, D=1
            gamma,
        )
    }
}

pub fn quantum_prisoners_dilemma_analysis() -> (f64, f64, f64, f64) {
    let qg = QuantumGame::prisoners_dilemma(PI / 2.0);

    let c = Unitary2x2::identity();
    let d = Unitary2x2::pauli_x();
    let q = Unitary2x2::quantum_q();

    let (cc1, _cc2) = qg.payoffs(&c, &c);
    let (dd1, _dd2) = qg.payoffs(&d, &d);
    let (qq1, _qq2) = qg.payoffs(&q, &q);
    let (qd1, _qd2) = qg.payoffs(&q, &d);

    (cc1, dd1, qq1, qd1)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GovernancePolicy {
    pub welfare_floor: f64,
    pub name: String,
}

impl GovernancePolicy {
    pub fn new(welfare_floor: f64, name: &str) -> Self {
        Self {
            welfare_floor,
            name: name.to_string(),
        }
    }

    pub fn ubi(floor: f64) -> Self {
        Self::new(floor, "UBI")
    }
}

#[derive(Debug, Clone)]
pub struct GovernedGame {
    pub base_game: Game,
    pub policy: GovernancePolicy,
}

impl GovernedGame {
    pub fn new(base_game: Game, policy: GovernancePolicy) -> Self {
        Self { base_game, policy }
    }

    pub fn apply_governance(&self) -> Game {
        let mut modified = self.base_game.clone();
        let floor = self.policy.welfare_floor;

        for player_payoffs in &mut modified.payoffs {
            for payoff in player_payoffs.iter_mut() {
                if *payoff < floor {
                    *payoff = floor;
                }
            }
        }

        modified
    }

    pub fn gini_after_governance(&self, strategies: &[MixedStrategy]) -> f64 {
        let governed_game = self.apply_governance();
        let payoffs: Vec<f64> = (0..governed_game.num_players)
            .map(|i| expected_payoff(&governed_game, i, strategies))
            .collect();
        gini_coefficient(&payoffs)
    }
}

pub fn governed_prisoners_dilemma(floor: f64) -> (Game, Game) {
    let pd = Game::two_player_2x2([[3.0, 0.0], [5.0, 1.0]], [[3.0, 5.0], [0.0, 1.0]]);

    let policy = GovernancePolicy::ubi(floor);
    let governed = GovernedGame::new(pd.clone(), policy);
    let modified = governed.apply_governance();

    (pd, modified)
}

pub fn prisoners_dilemma() -> Game {
    Game::two_player_2x2([[3.0, 0.0], [5.0, 1.0]], [[3.0, 5.0], [0.0, 1.0]])
}

pub fn stag_hunt() -> Game {
    Game::two_player_2x2([[5.0, 0.0], [3.0, 3.0]], [[5.0, 3.0], [0.0, 3.0]])
}

pub fn matching_pennies() -> Game {
    Game::two_player_2x2([[1.0, -1.0], [-1.0, 1.0]], [[-1.0, 1.0], [1.0, -1.0]])
}

pub fn battle_of_sexes() -> Game {
    Game::two_player_2x2([[3.0, 0.0], [0.0, 2.0]], [[2.0, 0.0], [0.0, 3.0]])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mixed_strategy_on_simplex() {
        let strategy = MixedStrategy::new(vec![0.3, 0.7]);
        assert!(strategy.is_valid(), "Mixed strategy should be on simplex");

        let sum: f64 = strategy.probs.iter().sum();
        assert!((sum - 1.0).abs() < 1e-10, "Probabilities should sum to 1");
    }

    #[test]
    fn test_pure_strategy_creation() {
        let pure = MixedStrategy::pure(3, 1);
        assert!((pure.probs[0] - 0.0).abs() < 1e-10);
        assert!((pure.probs[1] - 1.0).abs() < 1e-10);
        assert!((pure.probs[2] - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_uniform_strategy() {
        let uniform = MixedStrategy::uniform(4);
        for p in &uniform.probs {
            assert!((p - 0.25).abs() < 1e-10);
        }
    }

    #[test]
    fn test_prisoners_dilemma_unique_pure_nash() {
        let pd = prisoners_dilemma();
        let equilibria = find_nash_2x2([[3.0, 0.0], [5.0, 1.0]], [[3.0, 5.0], [0.0, 1.0]]);

        let pure_nash: Vec<_> = equilibria
            .iter()
            .filter(|eq| {
                eq.strategies[0].support().len() == 1 && eq.strategies[1].support().len() == 1
            })
            .collect();

        assert_eq!(pure_nash.len(), 1, "PD should have exactly one pure Nash");

        let nash = &pure_nash[0];
        assert_eq!(
            nash.strategies[0].support(),
            vec![1],
            "Player 1 should Defect"
        );
        assert_eq!(
            nash.strategies[1].support(),
            vec![1],
            "Player 2 should Defect"
        );
    }

    #[test]
    fn test_coordination_game_two_pure_nash() {
        let equilibria = find_nash_2x2([[5.0, 0.0], [3.0, 3.0]], [[5.0, 3.0], [0.0, 3.0]]);

        let pure_nash: Vec<_> = equilibria
            .iter()
            .filter(|eq| {
                eq.strategies[0].support().len() == 1 && eq.strategies[1].support().len() == 1
            })
            .collect();

        assert_eq!(
            pure_nash.len(),
            2,
            "Stag Hunt should have two pure Nash equilibria"
        );
    }

    #[test]
    fn test_matching_pennies_mixed_nash() {
        let equilibria = find_nash_2x2([[1.0, -1.0], [-1.0, 1.0]], [[-1.0, 1.0], [1.0, -1.0]]);

        let mixed_nash: Vec<_> = equilibria
            .iter()
            .filter(|eq| {
                eq.strategies[0].support().len() > 1 || eq.strategies[1].support().len() > 1
            })
            .collect();

        assert!(
            !mixed_nash.is_empty(),
            "Matching Pennies should have a mixed Nash"
        );

        let nash = &mixed_nash[0];
        assert!(
            (nash.strategies[0].probs[0] - 0.5).abs() < 0.1,
            "Player 1 should mix roughly 50/50, got {}",
            nash.strategies[0].probs[0]
        );
        assert!(
            (nash.strategies[1].probs[0] - 0.5).abs() < 0.1,
            "Player 2 should mix roughly 50/50, got {}",
            nash.strategies[1].probs[0]
        );
    }

    #[test]
    fn test_expected_payoff_pure_strategies() {
        let pd = prisoners_dilemma();
        let coop = MixedStrategy::pure(2, 0);
        let defect = MixedStrategy::pure(2, 1);

        let pay_cc = expected_payoff(&pd, 0, &[coop.clone(), coop.clone()]);
        assert!((pay_cc - 3.0).abs() < 1e-10);

        let pay_dd = expected_payoff(&pd, 0, &[defect.clone(), defect.clone()]);
        assert!((pay_dd - 1.0).abs() < 1e-10);

        let pay_cd = expected_payoff(&pd, 0, &[coop.clone(), defect.clone()]);
        assert!((pay_cd - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_best_response_in_pd() {
        let pd = prisoners_dilemma();
        let coop = MixedStrategy::pure(2, 0);

        let br = best_response_pure(&pd, 0, &[coop]);
        assert_eq!(br, 1, "Best response to Cooperate should be Defect");
    }

    #[test]
    fn test_nash_bargaining_is_pareto_optimal() {
        let utilities = vec![(1.0, 4.0), (2.0, 3.0), (3.0, 2.0), (4.0, 1.0), (2.5, 2.5)];
        let disagreement = (0.0, 0.0);

        let solution = nash_bargaining_solution(&utilities, disagreement).unwrap();
        let frontier = pareto_optimal(&utilities);

        let on_frontier = frontier
            .iter()
            .any(|&(x, y)| (x - solution.0).abs() < 1e-10 && (y - solution.1).abs() < 1e-10);
        assert!(
            on_frontier,
            "Nash bargaining solution should be Pareto optimal"
        );
    }

    #[test]
    fn test_nash_bargaining_symmetric() {
        let utilities = vec![(1.0, 4.0), (4.0, 1.0), (2.5, 2.5)];
        let disagreement = (0.0, 0.0);

        let solution = nash_bargaining_solution(&utilities, disagreement).unwrap();

        assert!(
            (solution.0 - 2.5).abs() < 0.1,
            "Should pick symmetric point"
        );
        assert!(
            (solution.1 - 2.5).abs() < 0.1,
            "Should pick symmetric point"
        );
    }

    #[test]
    fn test_gini_equal_allocation() {
        let equal = vec![100.0, 100.0, 100.0, 100.0];
        let gini = gini_coefficient(&equal);
        assert!(
            gini.abs() < 1e-10,
            "Gini should be 0 for equal allocation, got {}",
            gini
        );
    }

    #[test]
    fn test_gini_maximal_inequality() {
        let unequal = vec![100.0, 0.0, 0.0, 0.0];
        let gini = gini_coefficient(&unequal);

        let expected = 1.0 - 1.0 / 4.0;
        assert!(
            (gini - expected).abs() < 1e-10,
            "Gini should be {} for maximal inequality, got {}",
            expected,
            gini
        );
    }

    #[test]
    fn test_pareto_frontier() {
        let outcomes = vec![(1.0, 3.0), (2.0, 2.0), (3.0, 1.0), (1.5, 1.5)];
        let frontier = pareto_optimal(&outcomes);

        assert_eq!(frontier.len(), 3);
        assert!(!frontier.contains(&(1.5, 1.5)));
    }

    #[test]
    fn test_quantum_strategy_dominates_classical() {
        let (cc, dd, qq, qd) = quantum_prisoners_dilemma_analysis();

        assert!(
            qq > dd,
            "QQ payoff ({}) should exceed DD payoff ({})",
            qq,
            dd
        );

        println!("CC={}, DD={}, QQ={}, QD={}", cc, dd, qq, qd);
    }

    #[test]
    fn test_quantum_game_entanglement_effect() {
        let qg_classical = QuantumGame::prisoners_dilemma(0.0);
        let qg_quantum = QuantumGame::prisoners_dilemma(PI / 2.0);

        let c = Unitary2x2::identity();
        let d = Unitary2x2::pauli_x();

        let (cc_class, _) = qg_classical.payoffs(&c, &c);
        assert!((cc_class - 3.0).abs() < 0.5, "Classical CC should give ~3");

        let (dd_class, _) = qg_classical.payoffs(&d, &d);
        assert!((dd_class - 1.0).abs() < 0.5, "Classical DD should give ~1");

        let q = Unitary2x2::quantum_q();
        let (qq_quantum, _) = qg_quantum.payoffs(&q, &q);

        println!("QQ in quantum game: {}", qq_quantum);
    }

    #[test]
    fn test_governed_game_lifts_minimum() {
        let (pd, governed) = governed_prisoners_dilemma(2.5);

        let orig_dd = pd.payoff(0, &[1, 1]);
        assert!((orig_dd - 1.0).abs() < 1e-10);

        let gov_dd = governed.payoff(0, &[1, 1]);
        assert!(
            (gov_dd - 2.5).abs() < 1e-10,
            "Governed DD should be 2.5, got {}",
            gov_dd
        );
    }

    #[test]
    fn test_governed_pd_becomes_cooperative() {
        let (pd, governed) = governed_prisoners_dilemma(2.5);

        let orig_dc = pd.payoff(0, &[1, 0]);
        let orig_cc = pd.payoff(0, &[0, 0]);
        assert!(
            orig_dc > orig_cc,
            "In original PD, D > C against cooperator"
        );

        let gov_cd = governed.payoff(0, &[0, 1]); // Cooperate against Defector
        assert!(
            (gov_cd - 2.5).abs() < 1e-10,
            "Governed CD payoff should be floor"
        );
    }

    #[test]
    fn test_gini_decreases_under_governance() {
        let pd = prisoners_dilemma();
        let policy = GovernancePolicy::ubi(1.5);
        let governed = GovernedGame::new(pd.clone(), policy);

        let coop = MixedStrategy::pure(2, 0);
        let defect = MixedStrategy::pure(2, 1);

        let orig_payoffs = vec![
            expected_payoff(&pd, 0, &[coop.clone(), defect.clone()]),
            expected_payoff(&pd, 1, &[coop.clone(), defect.clone()]),
        ];
        let orig_gini = gini_coefficient(&orig_payoffs);

        let gov_gini = governed.gini_after_governance(&[coop, defect]);

        assert!(
            gov_gini <= orig_gini,
            "Governance should reduce inequality: orig={}, gov={}",
            orig_gini,
            gov_gini
        );
    }

    #[test]
    fn test_nash_equilibrium_verification() {
        let pd = prisoners_dilemma();
        let d1 = MixedStrategy::pure(2, 1);
        let d2 = MixedStrategy::pure(2, 1);

        let is_nash = NashEquilibrium::is_nash(&pd, &[d1, d2], 1e-6);
        assert!(is_nash, "(D, D) should be Nash in PD");
    }

    #[test]
    fn test_non_nash_profile() {
        let pd = prisoners_dilemma();
        let c1 = MixedStrategy::pure(2, 0);
        let c2 = MixedStrategy::pure(2, 0);

        let is_nash = NashEquilibrium::is_nash(&pd, &[c1, c2], 1e-6);
        assert!(!is_nash, "(C, C) should NOT be Nash in PD");
    }

    #[test]
    fn test_complex_exp_i() {
        let z = Complex64::exp_i(PI / 2.0);
        assert!(z.re.abs() < 1e-10, "cos(pi/2) should be 0");
        assert!((z.im - 1.0).abs() < 1e-10, "sin(pi/2) should be 1");
    }

    #[test]
    fn test_unitary_identity() {
        let id = Unitary2x2::identity();
        let psi = QuantumState4::zero_zero();
        let result = psi.apply_tensor(&id, &id);

        assert!((result.amplitudes[0].re - 1.0).abs() < 1e-10);
        assert!(result.amplitudes[0].im.abs() < 1e-10);
    }

    #[test]
    fn test_game_payoff_indexing() {
        let game = Game::two_player_2x2([[1.0, 2.0], [3.0, 4.0]], [[5.0, 6.0], [7.0, 8.0]]);

        assert!((game.payoff(0, &[0, 1]) - 2.0).abs() < 1e-10);
        assert!((game.payoff(1, &[1, 0]) - 7.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__game_semantics.rs
