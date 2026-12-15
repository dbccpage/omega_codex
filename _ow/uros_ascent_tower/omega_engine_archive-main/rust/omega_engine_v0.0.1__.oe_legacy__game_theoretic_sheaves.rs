
use itertools::iproduct;
use std::collections::VecDeque;

#[derive(Debug, Clone)]
pub struct MixedStrategy {
    pub probabilities: Vec<f64>,
}

impl MixedStrategy {
    const TOL: f64 = 1e-9;

    pub fn new(probs: Vec<f64>) -> Result<Self, &'static str> {
        if probs.is_empty() {
            return Err("Strategy must have at least one pure strategy");
        }
        if probs.iter().any(|&p| p < 0.0) {
            return Err("Probabilities must be non-negative");
        }
        let sum: f64 = probs.iter().sum();
        if (sum - 1.0).abs() > Self::TOL {
            return Err("Probabilities must sum to 1.0");
        }
        Ok(Self {
            probabilities: probs,
        })
    }

    pub fn pure(index: usize, total: usize) -> Self {
        let mut probs = vec![0.0; total];
        if index < total {
            probs[index] = 1.0;
        }
        Self {
            probabilities: probs,
        }
    }

    pub fn uniform(n: usize) -> Self {
        if n == 0 {
            return Self {
                probabilities: vec![],
            };
        }
        let p = 1.0 / (n as f64);
        Self {
            probabilities: vec![p; n],
        }
    }

    pub fn support(&self) -> Vec<usize> {
        self.probabilities
            .iter()
            .enumerate()
            .filter(|(_, &p)| p > Self::TOL)
            .map(|(i, _)| i)
            .collect()
    }

    pub fn len(&self) -> usize {
        self.probabilities.len()
    }

    pub fn is_empty(&self) -> bool {
        self.probabilities.is_empty()
    }

    pub fn is_pure(&self) -> bool {
        self.support().len() == 1
    }
}

#[derive(Debug, Clone)]
pub struct PayoffMatrix {
    pub rows: usize,
    pub cols: usize,
    pub player1: Vec<Vec<f64>>,
    pub player2: Vec<Vec<f64>>,
}

impl PayoffMatrix {
    pub fn expected_payoff(&self, s1: &MixedStrategy, s2: &MixedStrategy) -> (f64, f64) {
        iproduct!(0..self.rows.min(s1.len()), 0..self.cols.min(s2.len())).fold(
            (0.0, 0.0),
            |(ep1, ep2), (i, j)| {
                let prob = s1.probabilities[i] * s2.probabilities[j];
                (
                    ep1 + prob * self.player1[i][j],
                    ep2 + prob * self.player2[i][j],
                )
            },
        )
    }

    pub fn expected_payoff_pure(
        &self,
        player: usize,
        strategy: usize,
        opponent_mix: &MixedStrategy,
    ) -> f64 {
        if player == 0 {
            if strategy >= self.rows {
                return 0.0;
            }
            (0..self.cols.min(opponent_mix.len()))
                .map(|j| opponent_mix.probabilities[j] * self.player1[strategy][j])
                .sum()
        } else {
            if strategy >= self.cols {
                return 0.0;
            }
            (0..self.rows.min(opponent_mix.len()))
                .map(|i| opponent_mix.probabilities[i] * self.player2[i][strategy])
                .sum()
        }
    }
}

#[derive(Debug, Clone)]
pub struct NashEquilibrium {
    pub strategy1: MixedStrategy,
    pub strategy2: MixedStrategy,
    pub payoff1: f64,
    pub payoff2: f64,
    pub is_pure: bool,
    pub iterations: usize,
}

pub fn best_response(
    game: &PayoffMatrix,
    opponent_strategy: &MixedStrategy,
    player: usize,
) -> MixedStrategy {
    let num_strategies = if player == 0 { game.rows } else { game.cols };

    if num_strategies == 0 {
        return MixedStrategy {
            probabilities: vec![],
        };
    }

    let best_idx = (0..num_strategies)
        .max_by(|&i, &j| {
            let pi = game.expected_payoff_pure(player, i, opponent_strategy);
            let pj = game.expected_payoff_pure(player, j, opponent_strategy);
            pi.partial_cmp(&pj).unwrap_or(std::cmp::Ordering::Equal)
        })
        .unwrap_or(0);

    MixedStrategy::pure(best_idx, num_strategies)
}

pub fn find_nash_equilibrium(game: &PayoffMatrix, max_iter: usize, tol: f64) -> NashEquilibrium {
    let mut s1 = MixedStrategy::uniform(game.rows);
    let mut s2 = MixedStrategy::uniform(game.cols);

    let mut counts1 = vec![1.0; game.rows];
    let mut counts2 = vec![1.0; game.cols];

    let mut iterations = 0;

    for iter in 0..max_iter {
        iterations = iter + 1;

        let br1 = best_response(game, &s2, 0);
        let br2 = best_response(game, &s1, 1);

        br1.probabilities
            .iter()
            .enumerate()
            .for_each(|(i, &p)| counts1[i] += p);
        br2.probabilities
            .iter()
            .enumerate()
            .for_each(|(j, &p)| counts2[j] += p);

        let sum1: f64 = counts1.iter().sum();
        let sum2: f64 = counts2.iter().sum();

        let new_s1 = MixedStrategy {
            probabilities: counts1.iter().map(|&c| c / sum1).collect(),
        };
        let new_s2 = MixedStrategy {
            probabilities: counts2.iter().map(|&c| c / sum2).collect(),
        };

        let diff1: f64 = s1
            .probabilities
            .iter()
            .zip(new_s1.probabilities.iter())
            .map(|(a, b)| (a - b).abs())
            .sum();
        let diff2: f64 = s2
            .probabilities
            .iter()
            .zip(new_s2.probabilities.iter())
            .map(|(a, b)| (a - b).abs())
            .sum();

        s1 = new_s1;
        s2 = new_s2;

        if diff1 < tol && diff2 < tol {
            break;
        }
    }

    let (payoff1, payoff2) = game.expected_payoff(&s1, &s2);
    let is_pure = s1.is_pure() && s2.is_pure();

    NashEquilibrium {
        strategy1: s1,
        strategy2: s2,
        payoff1,
        payoff2,
        is_pure,
        iterations,
    }
}

pub fn is_nash_equilibrium(
    game: &PayoffMatrix,
    s1: &MixedStrategy,
    s2: &MixedStrategy,
    tol: f64,
) -> bool {
    let (current_p1, current_p2) = game.expected_payoff(s1, s2);

    let p1_can_deviate =
        (0..game.rows).any(|i| game.expected_payoff_pure(0, i, s2) > current_p1 + tol);

    let p2_can_deviate =
        (0..game.cols).any(|j| game.expected_payoff_pure(1, j, s1) > current_p2 + tol);

    !p1_can_deviate && !p2_can_deviate
}

pub fn find_pure_nash(game: &PayoffMatrix) -> Vec<(usize, usize)> {
    iproduct!(0..game.rows, 0..game.cols)
        .filter(|&(i, j)| {
            let p1_payoff = game.player1[i][j];
            let p1_best = !(0..game.rows).any(|k| game.player1[k][j] > p1_payoff);

            let p2_payoff = game.player2[i][j];
            let p2_best = !(0..game.cols).any(|k| game.player2[i][k] > p2_payoff);

            p1_best && p2_best
        })
        .collect()
}

#[derive(Debug, Clone)]
pub struct ExchangeGraph {
    pub num_assets: usize,
    pub rates: Vec<Vec<f64>>,
}

impl ExchangeGraph {
    pub fn new(rates: Vec<Vec<f64>>) -> Result<Self, &'static str> {
        let n = rates.len();
        if n == 0 {
            return Ok(Self {
                num_assets: 0,
                rates: vec![],
            });
        }

        if rates.iter().any(|row| row.len() != n) {
            return Err("Exchange rate matrix must be square");
        }

        const TOL: f64 = 1e-9;
        if (0..n).any(|i| (rates[i][i] - 1.0).abs() > TOL) {
            return Err("Diagonal entries must be 1.0 (rates[i][i] = 1.0)");
        }

        Ok(Self {
            num_assets: n,
            rates,
        })
    }

    pub fn is_consistent(&self, tol: f64) -> bool {
        iproduct!(0..self.num_assets, 0..self.num_assets)
            .all(|(i, j)| (self.rates[i][j] * self.rates[j][i] - 1.0).abs() <= tol)
    }

    pub fn log_rates(&self) -> Vec<Vec<f64>> {
        self.rates
            .iter()
            .map(|row| {
                row.iter()
                    .map(|&r| if r > 0.0 { r.ln() } else { f64::NEG_INFINITY })
                    .collect()
            })
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct ArbitrageResult {
    pub has_arbitrage: bool,
    pub h1_dimension: usize,
    pub arbitrage_cycles: Vec<Vec<usize>>,
    pub max_profit_ratio: f64,
    pub l1_tension: f64,
}

pub fn detect_arbitrage(graph: &ExchangeGraph) -> ArbitrageResult {
    let n = graph.num_assets;

    if n < 2 {
        return ArbitrageResult {
            has_arbitrage: false,
            h1_dimension: 0,
            arbitrage_cycles: vec![],
            max_profit_ratio: 1.0,
            l1_tension: 0.0,
        };
    }

    let log_rates = graph.log_rates();

    const TOL: f64 = 1e-9;
    let (l1_tension, has_arbitrage) = iproduct!(0..n, 0..n, 0..n)
        .filter(|&(i, j, k)| i != j && k != i && k != j)
        .fold((0.0, false), |(tension, arb), (i, j, k)| {
            let residual = log_rates[i][j] + log_rates[j][k] + log_rates[k][i];
            (tension + residual.abs(), arb || residual.abs() > TOL)
        });

    let arbitrage_cycles = find_arbitrage_cycles(graph, 5);

    let max_profit_ratio = arbitrage_cycles
        .iter()
        .map(|cycle| cycle_profit(graph, cycle))
        .fold(1.0, f64::max);

    let h1_dimension = if has_arbitrage {
        arbitrage_cycles.len().max(1)
    } else {
        0
    };

    ArbitrageResult {
        has_arbitrage,
        h1_dimension,
        arbitrage_cycles,
        max_profit_ratio,
        l1_tension,
    }
}

pub fn find_arbitrage_cycles(graph: &ExchangeGraph, max_length: usize) -> Vec<Vec<usize>> {
    let n = graph.num_assets;
    let mut cycles = Vec::new();

    if n < 2 || max_length < 2 {
        return cycles;
    }

    const PROFIT_THRESHOLD: f64 = 1.0 + 1e-9;

    for start in 0..n {
        let mut queue: VecDeque<(usize, Vec<usize>, f64)> = VecDeque::new();
        queue.push_back((start, vec![start], 1.0));

        while let Some((current, path, rate)) = queue.pop_front() {
            if path.len() > max_length {
                continue;
            }

            for next in 0..n {
                if next == current {
                    continue;
                }

                let new_rate = rate * graph.rates[current][next];

                if next == start && path.len() >= 2 {
                    if new_rate > PROFIT_THRESHOLD {
                        let mut cycle = path.clone();
                        cycle.push(start); // Close the cycle
                        cycles.push(cycle);
                    }
                } else if !path.contains(&next) && path.len() < max_length {
                    let mut new_path = path.clone();
                    new_path.push(next);
                    queue.push_back((next, new_path, new_rate));
                }
            }
        }
    }

    cycles
        .into_iter()
        .map(|c| normalize_cycle(&c))
        .fold(Vec::new(), |mut acc, normalized| {
            if !acc.contains(&normalized) {
                acc.push(normalized);
            }
            acc
        })
}

fn normalize_cycle(cycle: &[usize]) -> Vec<usize> {
    if cycle.len() <= 1 {
        return cycle.to_vec();
    }

    let core: Vec<usize> = if cycle.last() == cycle.first() && cycle.len() > 1 {
        cycle[..cycle.len() - 1].to_vec()
    } else {
        cycle.to_vec()
    };

    if core.is_empty() {
        return vec![];
    }

    let min_idx = core.iter().enumerate().min_by_key(|(_, &v)| v).unwrap().0;

    let mut rotated: Vec<usize> = core[min_idx..]
        .iter()
        .chain(core[..min_idx].iter())
        .copied()
        .collect();
    rotated.push(rotated[0]); // Close the cycle

    rotated
}

pub fn cycle_profit(graph: &ExchangeGraph, cycle: &[usize]) -> f64 {
    if cycle.len() < 2 {
        return 1.0;
    }

    cycle
        .windows(2)
        .filter_map(|pair| {
            let (from, to) = (pair[0], pair[1]);
            if from < graph.num_assets && to < graph.num_assets {
                Some(graph.rates[from][to])
            } else {
                None
            }
        })
        .product()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MarketPhase {
    Equilibrium,
    Inefficient,
    Volatile,
    Illiquid,
    Crashed,
}

#[derive(Debug, Clone)]
pub struct EconomicStateMachine {
    pub phase: MarketPhase,
    pub exchange_graph: ExchangeGraph,
    pub l1_tension: f64,
    pub tension_history: Vec<f64>,
    pub critical_threshold: f64,
}

impl EconomicStateMachine {
    pub fn new(graph: ExchangeGraph, critical_threshold: f64) -> Self {
        let arbitrage = detect_arbitrage(&graph);
        let phase = Self::compute_phase(&graph, arbitrage.l1_tension, critical_threshold);

        Self {
            phase,
            exchange_graph: graph,
            l1_tension: arbitrage.l1_tension,
            tension_history: vec![arbitrage.l1_tension],
            critical_threshold,
        }
    }

    pub fn update_rates(&mut self, new_rates: Vec<Vec<f64>>) {
        if let Ok(new_graph) = ExchangeGraph::new(new_rates) {
            let arbitrage = detect_arbitrage(&new_graph);
            self.l1_tension = arbitrage.l1_tension;
            self.tension_history.push(arbitrage.l1_tension);
            self.exchange_graph = new_graph;
            self.phase = self.determine_phase();
        }
    }

    pub fn determine_phase(&self) -> MarketPhase {
        Self::compute_phase(
            &self.exchange_graph,
            self.l1_tension,
            self.critical_threshold,
        )
    }

    fn compute_phase(
        graph: &ExchangeGraph,
        l1_tension: f64,
        critical_threshold: f64,
    ) -> MarketPhase {
        if l1_tension > critical_threshold {
            return MarketPhase::Crashed;
        }

        const LIQUIDITY_THRESHOLD: f64 = 1e-6;
        let is_illiquid = iproduct!(0..graph.num_assets, 0..graph.num_assets)
            .any(|(i, j)| i != j && graph.rates[i][j] < LIQUIDITY_THRESHOLD);
        if is_illiquid {
            return MarketPhase::Illiquid;
        }

        const VOLATILITY_THRESHOLD: f64 = 1.0;
        if l1_tension > VOLATILITY_THRESHOLD {
            return MarketPhase::Volatile;
        }

        let arbitrage = detect_arbitrage(graph);
        if arbitrage.has_arbitrage {
            return MarketPhase::Inefficient;
        }

        MarketPhase::Equilibrium
    }

    pub fn optimal_route(&self, from: usize, to: usize) -> (Vec<usize>, f64) {
        let n = self.exchange_graph.num_assets;

        if from >= n || to >= n {
            return (vec![], 0.0);
        }

        if from == to {
            return (vec![from], 1.0);
        }

        let mut dist = vec![f64::INFINITY; n];
        let mut pred = vec![None; n];
        dist[from] = 0.0;

        let log_rates = self.exchange_graph.log_rates();

        for _ in 0..n - 1 {
            for u in 0..n {
                if dist[u] == f64::INFINITY {
                    continue;
                }
                for v in 0..n {
                    if u == v {
                        continue;
                    }
                    let weight = -log_rates[u][v]; // Negative log for maximization
                    if weight.is_finite() && dist[u] + weight < dist[v] {
                        dist[v] = dist[u] + weight;
                        pred[v] = Some(u);
                    }
                }
            }
        }

        if dist[to] == f64::INFINITY {
            return (vec![], 0.0);
        }

        let mut path = vec![to];
        let mut current = to;
        while let Some(p) = pred[current] {
            path.push(p);
            current = p;
            if current == from {
                break;
            }
        }
        path.reverse();

        let amount: f64 = path
            .windows(2)
            .map(|pair| self.exchange_graph.rates[pair[0]][pair[1]])
            .product();

        (path, amount)
    }

    pub fn is_stable(&self) -> bool {
        self.phase == MarketPhase::Equilibrium
    }
}

pub fn prisoners_dilemma() -> PayoffMatrix {
    PayoffMatrix {
        rows: 2,
        cols: 2,
        player1: vec![
            vec![3.0, 0.0], // C vs C, C vs D
            vec![5.0, 1.0], // D vs C, D vs D
        ],
        player2: vec![
            vec![3.0, 5.0], // C vs C, C vs D
            vec![0.0, 1.0], // D vs C, D vs D
        ],
    }
}

pub fn matching_pennies() -> PayoffMatrix {
    PayoffMatrix {
        rows: 2,
        cols: 2,
        player1: vec![
            vec![1.0, -1.0], // H vs H, H vs T
            vec![-1.0, 1.0], // T vs H, T vs T
        ],
        player2: vec![
            vec![-1.0, 1.0], // H vs H, H vs T
            vec![1.0, -1.0], // T vs H, T vs T
        ],
    }
}

pub fn coordination_game() -> PayoffMatrix {
    PayoffMatrix {
        rows: 2,
        cols: 2,
        player1: vec![
            vec![2.0, 0.0], // A vs A, A vs B
            vec![0.0, 1.0], // B vs A, B vs B
        ],
        player2: vec![
            vec![2.0, 0.0], // A vs A, A vs B
            vec![0.0, 1.0], // B vs A, B vs B
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mixed_strategy_validation_sum_to_one() {
        let s = MixedStrategy::new(vec![0.5, 0.3, 0.2]).unwrap();
        assert_eq!(s.len(), 3);

        let result = MixedStrategy::new(vec![0.5, 0.3, 0.1]);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Probabilities must sum to 1.0");
    }

    #[test]
    fn test_mixed_strategy_negative_probability() {
        let result = MixedStrategy::new(vec![0.5, -0.2, 0.7]);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Probabilities must be non-negative");
    }

    #[test]
    fn test_pure_strategy_correctly_represented() {
        let pure = MixedStrategy::pure(1, 3);
        assert_eq!(pure.probabilities, vec![0.0, 1.0, 0.0]);
        assert!(pure.is_pure());
        assert_eq!(pure.support(), vec![1]);
    }

    #[test]
    fn test_uniform_strategy() {
        let uniform = MixedStrategy::uniform(4);
        assert_eq!(uniform.len(), 4);
        assert!(uniform
            .probabilities
            .iter()
            .all(|p| (p - 0.25).abs() < 1e-10));
    }

    #[test]
    fn test_prisoners_dilemma_has_dd_as_unique_pure_nash() {
        let pd = prisoners_dilemma();
        let pure_nash = find_pure_nash(&pd);

        assert_eq!(pure_nash.len(), 1);
        assert_eq!(pure_nash[0], (1, 1)); // Defect-Defect
    }

    #[test]
    fn test_matching_pennies_has_no_pure_nash() {
        let mp = matching_pennies();
        let pure_nash = find_pure_nash(&mp);

        assert!(pure_nash.is_empty());
    }

    #[test]
    fn test_matching_pennies_mixed_nash_is_uniform() {
        let mp = matching_pennies();
        let nash = find_nash_equilibrium(&mp, 1000, 0.01);

        assert!((nash.strategy1.probabilities[0] - 0.5).abs() < 0.1);
        assert!((nash.strategy1.probabilities[1] - 0.5).abs() < 0.1);
        assert!((nash.strategy2.probabilities[0] - 0.5).abs() < 0.1);
        assert!((nash.strategy2.probabilities[1] - 0.5).abs() < 0.1);
    }

    #[test]
    fn test_coordination_game_has_two_pure_nash() {
        let cg = coordination_game();
        let pure_nash = find_pure_nash(&cg);

        assert_eq!(pure_nash.len(), 2);
        assert!(pure_nash.contains(&(0, 0))); // (A, A)
        assert!(pure_nash.contains(&(1, 1))); // (B, B)
    }

    #[test]
    fn test_best_response_to_pure_strategy() {
        let pd = prisoners_dilemma();

        let opponent_cooperate = MixedStrategy::pure(0, 2);
        let br = best_response(&pd, &opponent_cooperate, 0);
        assert_eq!(br.support(), vec![1]); // Defect

        let opponent_defect = MixedStrategy::pure(1, 2);
        let br2 = best_response(&pd, &opponent_defect, 0);
        assert_eq!(br2.support(), vec![1]); // Defect (dominant strategy)
    }

    #[test]
    fn test_expected_payoff_computation() {
        let pd = prisoners_dilemma();

        let s1 = MixedStrategy::pure(0, 2);
        let s2 = MixedStrategy::pure(0, 2);
        let (p1, p2) = pd.expected_payoff(&s1, &s2);
        assert!((p1 - 3.0).abs() < 1e-10);
        assert!((p2 - 3.0).abs() < 1e-10);

        let s1_defect = MixedStrategy::pure(1, 2);
        let (p1, p2) = pd.expected_payoff(&s1_defect, &s2);
        assert!((p1 - 5.0).abs() < 1e-10);
        assert!((p2 - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_is_nash_equilibrium_verification() {
        let pd = prisoners_dilemma();
        let dd = (MixedStrategy::pure(1, 2), MixedStrategy::pure(1, 2));

        assert!(is_nash_equilibrium(&pd, &dd.0, &dd.1, 1e-9));

        let cc = (MixedStrategy::pure(0, 2), MixedStrategy::pure(0, 2));
        assert!(!is_nash_equilibrium(&pd, &cc.0, &cc.1, 1e-9));
    }

    #[test]
    fn test_consistent_exchange_rates_no_arbitrage() {
        let rates = vec![
            vec![1.0, 0.85, 0.75],              // USD -> USD, EUR, GBP
            vec![1.0 / 0.85, 1.0, 0.75 / 0.85], // EUR -> USD, EUR, GBP
            vec![1.0 / 0.75, 0.85 / 0.75, 1.0], // GBP -> USD, EUR, GBP
        ];

        let graph = ExchangeGraph::new(rates).unwrap();
        assert!(graph.is_consistent(1e-6));

        let result = detect_arbitrage(&graph);
        assert!(!result.has_arbitrage);
        assert_eq!(result.h1_dimension, 0);
    }

    #[test]
    fn test_triangular_arbitrage_detected() {
        let rates = vec![
            vec![1.0, 0.9, 1.0 / 1.5], // USD
            vec![1.0 / 0.9, 1.0, 0.8], // EUR
            vec![1.5, 1.0 / 0.8, 1.0], // GBP
        ];

        let graph = ExchangeGraph::new(rates).unwrap();
        let result = detect_arbitrage(&graph);

        assert!(result.has_arbitrage);
        assert!(result.h1_dimension > 0);
        assert!(!result.arbitrage_cycles.is_empty());
    }

    #[test]
    fn test_l1_tension_zero_for_consistent_market() {
        let rates = vec![
            vec![1.0, 2.0, 4.0],
            vec![0.5, 1.0, 2.0],
            vec![0.25, 0.5, 1.0],
        ];

        let graph = ExchangeGraph::new(rates).unwrap();
        let result = detect_arbitrage(&graph);

        assert!(result.l1_tension < 1e-6);
    }

    #[test]
    fn test_cycle_profit_greater_than_one_for_arbitrage() {
        let rates = vec![
            vec![1.0, 0.9, 0.0],
            vec![0.0, 1.0, 0.8],
            vec![1.5, 0.0, 1.0],
        ];

        let mut full_rates = rates.clone();
        full_rates[0][2] = 1.0 / 1.5;
        full_rates[1][0] = 1.0 / 0.9;
        full_rates[2][1] = 1.0 / 0.8;

        let graph = ExchangeGraph::new(full_rates).unwrap();

        let cycle = vec![0, 1, 2, 0];
        let profit = cycle_profit(&graph, &cycle);

        assert!(profit > 1.0);
        assert!((profit - 1.08).abs() < 1e-6);
    }

    #[test]
    fn test_optimal_route_finds_best_exchange_path() {
        let rates = vec![
            vec![1.0, 0.9, 0.8],              // USD -> USD, EUR, GBP
            vec![1.0 / 0.9, 1.0, 0.95],       // EUR -> USD, EUR, GBP
            vec![1.0 / 0.8, 1.0 / 0.95, 1.0], // GBP -> USD, EUR, GBP
        ];

        let graph = ExchangeGraph::new(rates).unwrap();
        let machine = EconomicStateMachine::new(graph, 100.0);

        let (path, amount) = machine.optimal_route(0, 2); // USD to GBP

        assert!(amount > 0.8); // Better than direct
        assert!((amount - 0.855).abs() < 1e-6);
        assert_eq!(path, vec![0, 1, 2]); // Via EUR
    }

    #[test]
    fn test_state_machine_transition_equilibrium_to_inefficient() {
        let consistent = vec![vec![1.0, 2.0], vec![0.5, 1.0]];

        let graph = ExchangeGraph::new(consistent).unwrap();
        let mut machine = EconomicStateMachine::new(graph, 100.0);

        assert_eq!(machine.phase, MarketPhase::Equilibrium);

        let inconsistent = vec![
            vec![1.0, 2.0],
            vec![0.6, 1.0], // 2.0 * 0.6 = 1.2 != 1.0
        ];

        machine.update_rates(inconsistent);

        assert_eq!(machine.phase, MarketPhase::Inefficient);
    }

    #[test]
    fn test_market_crash_detection_when_l1_exceeds_threshold() {
        let crashed_rates = vec![
            vec![1.0, 10.0, 0.01],
            vec![0.1, 1.0, 10.0],
            vec![100.0, 0.1, 1.0],
        ];

        let graph = ExchangeGraph::new(crashed_rates).unwrap();
        let machine = EconomicStateMachine::new(graph, 1.0); // Low threshold

        assert!(machine.phase == MarketPhase::Crashed || machine.phase == MarketPhase::Volatile);
    }

    #[test]
    fn test_economic_state_machine_stability_check() {
        let consistent = vec![
            vec![1.0, 2.0, 4.0],
            vec![0.5, 1.0, 2.0],
            vec![0.25, 0.5, 1.0],
        ];

        let graph = ExchangeGraph::new(consistent).unwrap();
        let machine = EconomicStateMachine::new(graph, 100.0);

        assert!(machine.is_stable());
    }

    #[test]
    fn test_exchange_graph_validates_diagonal() {
        let invalid = vec![
            vec![1.0, 2.0],
            vec![0.5, 0.9], // Should be 1.0
        ];

        let result = ExchangeGraph::new(invalid);
        assert!(result.is_err());
    }

    #[test]
    fn test_find_arbitrage_cycles_returns_profitable_only() {
        let rates = vec![
            vec![1.0, 0.9, 1.0 / 1.5],
            vec![1.0 / 0.9, 1.0, 0.8],
            vec![1.5, 1.0 / 0.8, 1.0],
        ];

        let graph = ExchangeGraph::new(rates).unwrap();
        let cycles = find_arbitrage_cycles(&graph, 4);

        assert!(
            cycles.iter().all(|cycle| {
                let profit = cycle_profit(&graph, cycle);
                profit > 1.0
            }),
            "Not all cycles are profitable"
        );
    }
}
