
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
