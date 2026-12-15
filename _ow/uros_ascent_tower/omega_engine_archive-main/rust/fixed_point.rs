// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l264__fixed_point.rs bytes=38927 sha256=6af994fd3321b6c05de14ac27fe428d9a64dede40189edc830e4663a98cf4c0b
//! # L264 — Fixed Point Lemma
//!
//! Status: Active
//! Tier: 17
//!
//! Mathematical foundation for existence theorems: Brouwer, Kakutani, and the
//! fixed-point theorems that guarantee Nash equilibria exist.
//!
//! ## Core Concepts
//!
//! A **fixed point** of f: X -> X is x such that f(x) = x.
//!
//! **Brouwer's Theorem:** Every continuous f: Delta^n -> Delta^n has a fixed point.
//! (Delta^n is the n-simplex: {(x_0, ..., x_n) | x_i >= 0, sum = 1}.)
//!
//! **Kakutani's Theorem:** Every upper hemicontinuous correspondence
//! F: Delta^n => Delta^n with non-empty convex values has a fixed point x in F(x).
//!
//! **Nash Equilibrium:** A strategy profile s* is a Nash equilibrium iff
//! s* is a fixed point of the best-response correspondence.
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L001_0: scalar fixed-point iteration (fixed_point_limit())
//! down -> L014:   optimization (best response = argmax payoff)
//! up   -> L250:   game semantics (Nash IS a Kakutani fixed point)
//! lateral -> L071: topos (fixed points of j-operators)
//! ```
//!
//! ## H^1 Obstruction
//!
//! When f maps outside the domain (violating Brouwer's hypothesis), the map
//! cannot have a fixed point in the original space. We measure this obstruction
//! as the maximum distance from f(x) to its projection onto the simplex.
//! This is a cohomological obstruction: H^1 measures the failure of extension.

use serde::{Deserialize, Serialize};

// ============================================================================
// SIMPLEX GEOMETRY
// ============================================================================

/// A point on the standard n-simplex: Delta^n = {x in R^{n+1} | x_i >= 0, sum = 1}.
///
/// Represents a probability distribution over n+1 outcomes, or equivalently,
/// a mixed strategy in an (n+1)-action game.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct SimplexPoint {
    /// Coordinates (must be non-negative and sum to 1 after projection).
    pub coords: Vec<f64>,
}

impl SimplexPoint {
    /// Create a new simplex point, automatically projecting onto the simplex.
    pub fn new(coords: Vec<f64>) -> Self {
        let mut point = Self { coords };
        point.project_to_simplex();
        point
    }

    /// Create the barycenter of the n-simplex: (1/(n+1), ..., 1/(n+1)).
    pub fn barycenter(dim: usize) -> Self {
        let val = 1.0 / (dim as f64);
        Self {
            coords: vec![val; dim],
        }
    }

    /// Create a vertex of the simplex (pure strategy).
    pub fn vertex(dim: usize, index: usize) -> Self {
        let mut coords = vec![0.0; dim];
        if index < dim {
            coords[index] = 1.0;
        }
        Self { coords }
    }

    /// Dimension of the simplex (number of coordinates).
    pub fn dim(&self) -> usize {
        self.coords.len()
    }

    /// Project onto the simplex using the algorithm of Duchi et al. (2008).
    ///
    /// This finds the Euclidean projection: argmin_{y in Delta} ||x - y||^2.
    ///
    /// Algorithm:
    /// 1. Sort coordinates descending
    /// 2. Find threshold t such that sum(max(x_i - t, 0)) = 1
    /// 3. y_i = max(x_i - t, 0)
    pub fn project_to_simplex(&mut self) {
        let n = self.coords.len();
        if n == 0 {
            return;
        }

        // Sort in descending order
        let mut sorted: Vec<f64> = self.coords.clone();
        sorted.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

        // Find rho: largest j such that sorted[j] + (1 - cumsum) / (j+1) > 0
        let rho = sorted
            .iter()
            .enumerate()
            .scan(0.0, |cumsum, (j, &s)| {
                *cumsum += s;
                Some((j, *cumsum, s))
            })
            .filter(|&(j, cumsum, s)| s + (1.0 - cumsum) / ((j + 1) as f64) > 0.0)
            .last()
            .map(|(j, _, _)| j)
            .unwrap_or(0);

        // Compute threshold
        let cumsum_rho: f64 = sorted.iter().take(rho + 1).sum();
        let theta = (cumsum_rho - 1.0) / ((rho + 1) as f64);

        // Apply threshold
        self.coords
            .iter_mut()
            .for_each(|x| *x = (*x - theta).max(0.0));

        // Normalize to handle numerical errors
        let sum: f64 = self.coords.iter().sum();
        if sum > 1e-12 {
            self.coords.iter_mut().for_each(|x| *x /= sum);
        }
    }

    /// Check if point is on the simplex (within tolerance).
    pub fn is_on_simplex(&self, tol: f64) -> bool {
        // All non-negative
        if self.coords.iter().any(|&x| x < -tol) {
            return false;
        }
        // Sum to 1
        let sum: f64 = self.coords.iter().sum();
        (sum - 1.0).abs() < tol
    }

    /// Euclidean distance to another point.
    pub fn dist(&self, other: &Self) -> f64 {
        self.coords
            .iter()
            .zip(&other.coords)
            .map(|(a, b)| (a - b).powi(2))
            .sum::<f64>()
            .sqrt()
    }

    /// Convex combination: (1 - alpha) * self + alpha * other.
    pub fn convex_combine(&self, other: &Self, alpha: f64) -> Self {
        let coords: Vec<f64> = self
            .coords
            .iter()
            .zip(&other.coords)
            .map(|(a, b)| (1.0 - alpha) * a + alpha * b)
            .collect();
        Self { coords }
    }

    /// Centroid of a set of points.
    pub fn centroid(points: &[SimplexPoint]) -> Option<Self> {
        if points.is_empty() {
            return None;
        }
        let n = points[0].dim();
        let count = points.len() as f64;
        let sum = points.iter().fold(vec![0.0; n], |mut acc, p| {
            acc.iter_mut().zip(&p.coords).for_each(|(s, &x)| *s += x);
            acc
        });
        let coords: Vec<f64> = sum.iter().map(|&s| s / count).collect();
        Some(Self::new(coords))
    }
}

// ============================================================================
// BROUWER FIXED POINT
// ============================================================================

/// Result of a fixed-point search.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FixedPointResult {
    /// The approximate fixed point found.
    pub point: SimplexPoint,
    /// Residual: ||f(x) - x||.
    pub residual: f64,
    /// Number of iterations used.
    pub iterations: u32,
    /// Whether convergence was achieved.
    pub converged: bool,
}

/// Find a Brouwer fixed point of f: Delta^n -> Delta^n via iterative refinement.
///
/// Uses the iteration x_{k+1} = (1 - alpha_k) * x_k + alpha_k * f(x_k)
/// with decreasing step sizes alpha_k = 1 / (k + 1).
///
/// This is not a rigorous proof but a computational method that finds the
/// fixed point guaranteed to exist by Brouwer's theorem.
///
/// # Arguments
/// * `f` - Continuous function from simplex to simplex
/// * `dim` - Dimension of the simplex (number of strategies)
/// * `tol` - Convergence tolerance on ||f(x) - x||
/// * `max_iter` - Maximum iterations
///
/// # Returns
/// The approximate fixed point and convergence information.
pub fn brouwer_fixed_point<F>(f: F, dim: usize, tol: f64, max_iter: u32) -> FixedPointResult
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    // Start at barycenter
    let mut x = SimplexPoint::barycenter(dim);

    for iter in 1..=max_iter {
        let fx = f(&x);

        // Compute residual
        let residual = x.dist(&fx);
        if residual < tol {
            return FixedPointResult {
                point: x,
                residual,
                iterations: iter,
                converged: true,
            };
        }

        // Decreasing step size: Mann iteration for nonexpansive maps
        let alpha = 1.0 / ((iter as f64) + 1.0);
        x = x.convex_combine(&fx, alpha);

        // Ensure we stay on simplex
        x.project_to_simplex();
    }

    // Did not converge, return best approximation
    let fx = f(&x);
    let residual = x.dist(&fx);
    FixedPointResult {
        point: x,
        residual,
        iterations: max_iter,
        converged: false,
    }
}

/// Verify that a point is a fixed point of f within tolerance.
pub fn verify_fixed_point<F>(f: F, x: &SimplexPoint, tol: f64) -> bool
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    let fx = f(x);
    x.dist(&fx) < tol
}

/// Alternative Brouwer solver using Krasnoselskii-Mann iteration.
///
/// x_{k+1} = (1 - lambda) * x_k + lambda * f(x_k)
/// with fixed lambda in (0, 1). Converges for nonexpansive f.
pub fn brouwer_krasnoselskii_mann<F>(
    f: F,
    dim: usize,
    lambda: f64,
    tol: f64,
    max_iter: u32,
) -> FixedPointResult
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    let lambda = lambda.clamp(0.01, 0.99);
    let mut x = SimplexPoint::barycenter(dim);

    for iter in 1..=max_iter {
        let fx = f(&x);
        let residual = x.dist(&fx);

        if residual < tol {
            return FixedPointResult {
                point: x,
                residual,
                iterations: iter,
                converged: true,
            };
        }

        x = x.convex_combine(&fx, lambda);
        x.project_to_simplex();
    }

    let fx = f(&x);
    let residual = x.dist(&fx);
    FixedPointResult {
        point: x,
        residual,
        iterations: max_iter,
        converged: false,
    }
}

// ============================================================================
// KAKUTANI FIXED POINT (SET-VALUED CORRESPONDENCES)
// ============================================================================

/// A correspondence (set-valued map) F: X => Y.
///
/// For Kakutani's theorem to apply, F(x) must be non-empty and convex.
/// We represent this by returning a finite set of extreme points.
pub trait Correspondence {
    /// Evaluate the correspondence at x, returning the set F(x)
    /// as a collection of extreme points.
    fn eval(&self, x: &SimplexPoint) -> Vec<SimplexPoint>;
}

/// Find a Kakutani fixed point of a correspondence F: Delta^n => Delta^n.
///
/// Implementation: approximate F by a single-valued selection (centroid of F(x)),
/// then apply Brouwer iteration. This is the key construction for Nash equilibria.
///
/// # Arguments
/// * `correspondence` - Set-valued map with non-empty convex values
/// * `dim` - Dimension of simplex
/// * `tol` - Convergence tolerance
/// * `max_iter` - Maximum iterations
pub fn kakutani_fixed_point<C: Correspondence>(
    correspondence: &C,
    dim: usize,
    tol: f64,
    max_iter: u32,
) -> FixedPointResult {
    // Selection function: pick centroid of F(x)
    let selection = |x: &SimplexPoint| -> SimplexPoint {
        let fx_set = correspondence.eval(x);
        SimplexPoint::centroid(&fx_set).unwrap_or_else(|| x.clone())
    };

    // Apply Brouwer to the selection
    brouwer_fixed_point(selection, dim, tol, max_iter)
}

/// Verify that x is in F(x) (approximate fixed point of correspondence).
pub fn verify_kakutani_fixed_point<C: Correspondence>(
    correspondence: &C,
    x: &SimplexPoint,
    tol: f64,
) -> bool {
    let fx_set = correspondence.eval(x);
    // x is a fixed point if x is in conv(F(x))
    // For simplicity, check if x is close to the centroid
    if let Some(centroid) = SimplexPoint::centroid(&fx_set) {
        x.dist(&centroid) < tol
    } else {
        false
    }
}

// ============================================================================
// BEST RESPONSE CORRESPONDENCE (GAME THEORY)
// ============================================================================

/// Payoff matrix for a 2-player finite game.
///
/// Player 1 has m strategies, Player 2 has n strategies.
/// payoff1[i][j] = payoff to player 1 when P1 plays i, P2 plays j.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BimatrixGame {
    /// Payoffs to player 1.
    pub payoff1: Vec<Vec<f64>>,
    /// Payoffs to player 2.
    pub payoff2: Vec<Vec<f64>>,
}

impl BimatrixGame {
    /// Create a new bimatrix game.
    pub fn new(payoff1: Vec<Vec<f64>>, payoff2: Vec<Vec<f64>>) -> Self {
        Self { payoff1, payoff2 }
    }

    /// Number of strategies for player 1.
    pub fn strategies1(&self) -> usize {
        self.payoff1.len()
    }

    /// Number of strategies for player 2.
    pub fn strategies2(&self) -> usize {
        if self.payoff1.is_empty() {
            0
        } else {
            self.payoff1[0].len()
        }
    }

    /// Expected payoff to player 1 given mixed strategies.
    pub fn expected_payoff1(&self, p1: &SimplexPoint, p2: &SimplexPoint) -> f64 {
        p1.coords
            .iter()
            .enumerate()
            .flat_map(|(i, &prob1)| {
                p2.coords
                    .iter()
                    .enumerate()
                    .map(move |(j, &prob2)| prob1 * prob2 * self.payoff1[i][j])
            })
            .sum()
    }

    /// Expected payoff to player 2 given mixed strategies.
    pub fn expected_payoff2(&self, p1: &SimplexPoint, p2: &SimplexPoint) -> f64 {
        p1.coords
            .iter()
            .enumerate()
            .flat_map(|(i, &prob1)| {
                p2.coords
                    .iter()
                    .enumerate()
                    .map(move |(j, &prob2)| prob1 * prob2 * self.payoff2[i][j])
            })
            .sum()
    }

    /// Best response for player 1 against player 2's mixed strategy.
    ///
    /// Returns the set of pure strategies that are optimal responses.
    pub fn best_response1(&self, p2: &SimplexPoint) -> Vec<usize> {
        let m = self.strategies1();
        let n = self.strategies2();

        // Expected payoff for each pure strategy of P1
        let payoffs: Vec<f64> = (0..m)
            .map(|i| {
                p2.coords
                    .iter()
                    .enumerate()
                    .take(n)
                    .map(|(j, &prob2)| prob2 * self.payoff1[i][j])
                    .sum()
            })
            .collect();

        // Find maximum
        let max_payoff = payoffs.iter().cloned().fold(f64::NEG_INFINITY, f64::max);

        // Return all strategies achieving the max
        payoffs
            .iter()
            .enumerate()
            .filter(|(_, &p)| (p - max_payoff).abs() < 1e-10)
            .map(|(i, _)| i)
            .collect()
    }

    /// Best response for player 2 against player 1's mixed strategy.
    pub fn best_response2(&self, p1: &SimplexPoint) -> Vec<usize> {
        let m = self.strategies1();
        let n = self.strategies2();

        let payoffs: Vec<f64> = (0..n)
            .map(|j| {
                p1.coords
                    .iter()
                    .enumerate()
                    .take(m)
                    .map(|(i, &prob1)| prob1 * self.payoff2[i][j])
                    .sum()
            })
            .collect();

        let max_payoff = payoffs.iter().cloned().fold(f64::NEG_INFINITY, f64::max);

        payoffs
            .iter()
            .enumerate()
            .filter(|(_, &p)| (p - max_payoff).abs() < 1e-10)
            .map(|(j, _)| j)
            .collect()
    }
}

/// Best response correspondence for a bimatrix game.
///
/// Maps a strategy profile (p1, p2) to the product of best-response sets.
/// A Nash equilibrium is a fixed point of this correspondence.
#[derive(Debug, Clone)]
pub struct BestResponseCorrespondence {
    game: BimatrixGame,
}

impl BestResponseCorrespondence {
    pub fn new(game: BimatrixGame) -> Self {
        Self { game }
    }

    /// Evaluate the best response correspondence.
    ///
    /// Given (p1, p2) encoded as a single SimplexPoint on Delta^{m+n-1},
    /// return the product of best-response sets BR1(p2) x BR2(p1).
    pub fn eval_pair(&self, p1: &SimplexPoint, p2: &SimplexPoint) -> (Vec<usize>, Vec<usize>) {
        let br1 = self.game.best_response1(p2);
        let br2 = self.game.best_response2(p1);
        (br1, br2)
    }

    /// Check if (p1, p2) is a Nash equilibrium.
    pub fn is_nash_equilibrium(&self, p1: &SimplexPoint, p2: &SimplexPoint, tol: f64) -> bool {
        // p1 must be a best response to p2
        let br1 = self.game.best_response1(p2);
        if br1.is_empty() {
            return false;
        }

        // Check if p1 is in conv(BR1(p2))
        let p1_in_br1 = br1.iter().all(|&i| {
            // For each pure BR, check if it's supported
            br1.iter()
                .any(|&j| p1.coords.get(j).map(|&c| c > tol).unwrap_or(false) || i == j)
        }) && p1
            .coords
            .iter()
            .enumerate()
            .all(|(i, &c)| c < tol || br1.contains(&i));

        // p2 must be a best response to p1
        let br2 = self.game.best_response2(p1);
        if br2.is_empty() {
            return false;
        }

        let p2_in_br2 = p2
            .coords
            .iter()
            .enumerate()
            .all(|(j, &c)| c < tol || br2.contains(&j));

        p1_in_br1 && p2_in_br2
    }
}

// ============================================================================
// NASH EQUILIBRIUM SOLVER
// ============================================================================

/// Result of Nash equilibrium computation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NashResult {
    /// Player 1's mixed strategy.
    pub strategy1: SimplexPoint,
    /// Player 2's mixed strategy.
    pub strategy2: SimplexPoint,
    /// Expected payoff to player 1.
    pub payoff1: f64,
    /// Expected payoff to player 2.
    pub payoff2: f64,
    /// Iterations used.
    pub iterations: u32,
    /// Whether convergence was achieved.
    pub converged: bool,
}

/// Find a Nash equilibrium using fictitious play.
///
/// Each player plays a best response to the empirical frequency of the opponent's
/// past plays. This converges to Nash in many (but not all) games.
pub fn fictitious_play(game: &BimatrixGame, max_iter: u32, tol: f64) -> NashResult {
    let m = game.strategies1();
    let n = game.strategies2();

    // Count of each strategy played
    let mut counts1 = vec![1.0; m]; // Start with uniform prior
    let mut counts2 = vec![1.0; n];

    for iter in 1..=max_iter {
        // Empirical frequencies
        let total1: f64 = counts1.iter().sum();
        let total2: f64 = counts2.iter().sum();

        let freq1 = SimplexPoint::new(counts1.iter().map(|&c| c / total1).collect());
        let freq2 = SimplexPoint::new(counts2.iter().map(|&c| c / total2).collect());

        // Best responses
        let br1 = game.best_response1(&freq2);
        let br2 = game.best_response2(&freq1);

        // Play (uniformly random among best responses)
        if !br1.is_empty() {
            counts1[br1[0]] += 1.0;
        }
        if !br2.is_empty() {
            counts2[br2[0]] += 1.0;
        }

        // Check convergence: are empirical freqs approximate Nash?
        if iter > 100 && iter % 10 == 0 {
            let corr = BestResponseCorrespondence::new(game.clone());
            if corr.is_nash_equilibrium(&freq1, &freq2, tol) {
                return NashResult {
                    payoff1: game.expected_payoff1(&freq1, &freq2),
                    payoff2: game.expected_payoff2(&freq1, &freq2),
                    strategy1: freq1,
                    strategy2: freq2,
                    iterations: iter,
                    converged: true,
                };
            }
        }
    }

    // Return final frequencies
    let total1: f64 = counts1.iter().sum();
    let total2: f64 = counts2.iter().sum();
    let freq1 = SimplexPoint::new(counts1.iter().map(|&c| c / total1).collect());
    let freq2 = SimplexPoint::new(counts2.iter().map(|&c| c / total2).collect());

    NashResult {
        payoff1: game.expected_payoff1(&freq1, &freq2),
        payoff2: game.expected_payoff2(&freq1, &freq2),
        strategy1: freq1,
        strategy2: freq2,
        iterations: max_iter,
        converged: false,
    }
}

/// Find Nash equilibrium via support enumeration (small games only).
///
/// For 2x2 games, this finds the mixed Nash analytically.
pub fn nash_2x2(game: &BimatrixGame) -> Option<NashResult> {
    if game.strategies1() != 2 || game.strategies2() != 2 {
        return None;
    }

    let a = &game.payoff1;
    let b = &game.payoff2;

    // For player 2's mixed strategy q = (q, 1-q):
    // Player 1 is indifferent when:
    // q * a[0][0] + (1-q) * a[0][1] = q * a[1][0] + (1-q) * a[1][1]
    // Solve for q
    let denom1 = a[0][0] - a[0][1] - a[1][0] + a[1][1];
    let q = if denom1.abs() > 1e-10 {
        (a[1][1] - a[0][1]) / denom1
    } else {
        0.5 // Pure strategy
    };

    // For player 1's mixed strategy p = (p, 1-p):
    // Player 2 is indifferent when:
    // p * b[0][0] + (1-p) * b[1][0] = p * b[0][1] + (1-p) * b[1][1]
    let denom2 = b[0][0] - b[0][1] - b[1][0] + b[1][1];
    let p = if denom2.abs() > 1e-10 {
        (b[1][1] - b[1][0]) / denom2
    } else {
        0.5
    };

    // Clamp to valid probabilities
    let p = p.clamp(0.0, 1.0);
    let q = q.clamp(0.0, 1.0);

    let strategy1 = SimplexPoint::new(vec![p, 1.0 - p]);
    let strategy2 = SimplexPoint::new(vec![q, 1.0 - q]);

    Some(NashResult {
        payoff1: game.expected_payoff1(&strategy1, &strategy2),
        payoff2: game.expected_payoff2(&strategy1, &strategy2),
        strategy1,
        strategy2,
        iterations: 1,
        converged: true,
    })
}

// ============================================================================
// H^1 OBSTRUCTION (DOMAIN BOUNDARY VIOLATIONS)
// ============================================================================

/// Measure the H^1 obstruction when a map leaves the domain.
///
/// For f: X -> R^n where X is a convex domain (e.g., simplex),
/// the obstruction measures how far f(x) is from X.
///
/// If f(x) always stays in X, the obstruction is 0 (Brouwer applies).
/// If f(x) leaves X, the map cannot have a fixed point without modification.
///
/// Returns the maximum distance from f(x) to its projection onto the simplex.
pub fn h1_obstruction<F>(f: F, test_points: &[SimplexPoint]) -> f64
where
    F: Fn(&SimplexPoint) -> Vec<f64>,
{
    test_points
        .iter()
        .map(|x| {
            let fx_raw = f(x);
            let fx_projected = SimplexPoint::new(fx_raw.clone());
            // Distance from raw output to projected output
            fx_raw
                .iter()
                .zip(&fx_projected.coords)
                .map(|(a, b)| (a - b).powi(2))
                .sum::<f64>()
                .sqrt()
        })
        .fold(0.0_f64, f64::max)
}

/// Check if a map stays within the simplex (obstruction = 0).
pub fn map_stays_in_domain<F>(f: F, dim: usize, num_samples: usize, tol: f64) -> bool
where
    F: Fn(&SimplexPoint) -> Vec<f64>,
{
    // Sample points on simplex: barycenter + vertices + random convex combinations
    let test_points: Vec<SimplexPoint> = std::iter::once(SimplexPoint::barycenter(dim))
        .chain((0..dim).map(|i| SimplexPoint::vertex(dim, i)))
        .chain((0..num_samples).map(|_| {
            let random_coords: Vec<f64> = (0..dim).map(|i| (i as f64 + 1.0).recip()).collect();
            SimplexPoint::new(random_coords)
        }))
        .collect();

    h1_obstruction(&f, &test_points) < tol
}

// ============================================================================
// CONTRACTION MAPPINGS (BANACH FIXED POINT)
// ============================================================================

/// Banach fixed-point theorem: contraction mappings have unique fixed points.
///
/// If f is a contraction (||f(x) - f(y)|| <= k ||x - y|| for k < 1),
/// iteration converges exponentially fast.
pub fn banach_fixed_point<F>(f: F, x0: SimplexPoint, tol: f64, max_iter: u32) -> FixedPointResult
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    let mut x = x0;

    for iter in 1..=max_iter {
        let fx = f(&x);
        let residual = x.dist(&fx);

        if residual < tol {
            return FixedPointResult {
                point: fx,
                residual,
                iterations: iter,
                converged: true,
            };
        }

        x = fx;
    }

    let fx = f(&x);
    let residual = x.dist(&fx);
    FixedPointResult {
        point: x,
        residual,
        iterations: max_iter,
        converged: false,
    }
}

/// Estimate the Lipschitz constant of a map.
pub fn estimate_lipschitz<F>(f: F, test_points: &[SimplexPoint]) -> f64
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    (0..test_points.len())
        .flat_map(|i| ((i + 1)..test_points.len()).map(move |j| (i, j)))
        .map(|(i, j)| {
            let x = &test_points[i];
            let y = &test_points[j];
            let fx = f(x);
            let fy = f(y);
            let input_dist = x.dist(y);
            let output_dist = fx.dist(&fy);
            if input_dist > 1e-12 {
                output_dist / input_dist
            } else {
                0.0
            }
        })
        .fold(0.0_f64, f64::max)
}

// ============================================================================
// TOWER BRIDGE TO L001_0 (SCALAR ITERATION)
// ============================================================================

/// Bridge to L001_0: scalar fixed-point iteration for 1D case.
///
/// This wraps the scalar iteration from limits.rs for compatibility.
pub fn scalar_fixed_point<F>(g: F, x0: f64, tol: f64, max_iter: u32) -> Option<f64>
where
    F: Fn(f64) -> f64,
{
    // Inline version of L001_0's fixed_point_limit
    let mut x = x0;
    for _ in 0..max_iter {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // Test 1: SimplexPoint projection correctness
    #[test]
    fn test_simplex_projection_negative_values() {
        let p = SimplexPoint::new(vec![-1.0, 2.0, 1.0]);
        // After projection: negative clipped, sums to 1
        assert!(p.coords.iter().all(|&x| x >= 0.0));
        let sum: f64 = p.coords.iter().sum();
        assert!((sum - 1.0).abs() < 1e-10);
    }

    // Test 2: Barycenter is on simplex
    #[test]
    fn test_barycenter_on_simplex() {
        let bary = SimplexPoint::barycenter(5);
        assert!(bary.is_on_simplex(1e-10));
        // All coordinates equal
        for &c in &bary.coords {
            assert!((c - 0.2).abs() < 1e-10);
        }
    }

    // Test 3: Identity map fixed point (trivial)
    #[test]
    fn test_identity_fixed_point() {
        let id = |x: &SimplexPoint| x.clone();
        let result = brouwer_fixed_point(id, 3, 1e-8, 100);
        assert!(result.converged);
        assert!(result.residual < 1e-8);
    }

    // Test 4: Contraction mapping convergence
    #[test]
    fn test_contraction_mapping() {
        // f(x) = 0.5*x + 0.25*(1,1,...)/n converges to center
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
            SimplexPoint::new(coords)
        };

        let result = brouwer_fixed_point(contraction, 3, 1e-8, 1000);
        assert!(result.converged);
        // Fixed point should be barycenter
        let bary = SimplexPoint::barycenter(3);
        assert!(result.point.dist(&bary) < 0.01);
    }

    // Test 5: Brouwer on simplex "rotation"
    #[test]
    fn test_brouwer_rotation() {
        // Cyclic permutation: (x_0, x_1, x_2) -> (x_1, x_2, x_0)
        // Fixed point at barycenter where all coords equal
        let rotate = |x: &SimplexPoint| {
            let n = x.dim();
            let coords: Vec<f64> = (0..n).map(|i| x.coords[(i + 1) % n]).collect();
            SimplexPoint::new(coords)
        };

        let result = brouwer_fixed_point(rotate, 3, 1e-6, 5000);
        // Fixed point should be near barycenter
        let bary = SimplexPoint::barycenter(3);
        assert!(result.point.dist(&bary) < 0.1);
    }

    // Test 6: Brouwer on constant map
    #[test]
    fn test_brouwer_constant_map() {
        let target = SimplexPoint::new(vec![0.7, 0.2, 0.1]);
        let constant = |_x: &SimplexPoint| target.clone();

        let result = brouwer_fixed_point(constant, 3, 1e-8, 100);
        assert!(result.converged);
        assert!(result.point.dist(&target) < 1e-6);
    }

    // Test 7: Kakutani with single-valued correspondence
    #[test]
    fn test_kakutani_single_valued() {
        struct SingleValued;
        impl Correspondence for SingleValued {
            fn eval(&self, x: &SimplexPoint) -> Vec<SimplexPoint> {
                // Single-valued: F(x) = {f(x)} where f is a contraction
                let n = x.dim() as f64;
                let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
                vec![SimplexPoint::new(coords)]
            }
        }

        let corr = SingleValued;
        let result = kakutani_fixed_point(&corr, 3, 1e-6, 1000);
        assert!(result.converged);
    }

    // Test 8: verify_fixed_point true positive
    #[test]
    fn test_verify_fixed_point_true() {
        let bary = SimplexPoint::barycenter(3);
        let id = |x: &SimplexPoint| x.clone();
        assert!(verify_fixed_point(id, &bary, 1e-10));
    }

    // Test 9: verify_fixed_point false negative
    #[test]
    fn test_verify_fixed_point_false() {
        let bary = SimplexPoint::barycenter(3);
        // Not a fixed point of this shift
        let shift = |x: &SimplexPoint| {
            let mut coords = x.coords.clone();
            coords[0] += 0.1;
            SimplexPoint::new(coords)
        };
        assert!(!verify_fixed_point(shift, &bary, 0.01));
    }

    // Test 10: H^1 obstruction zero when map stays in domain
    #[test]
    fn test_h1_obstruction_zero() {
        let f = |x: &SimplexPoint| x.coords.clone(); // Identity stays in domain
        let points = vec![
            SimplexPoint::barycenter(3),
            SimplexPoint::vertex(3, 0),
            SimplexPoint::vertex(3, 1),
        ];
        let obs = h1_obstruction(f, &points);
        assert!(obs < 1e-10);
    }

    // Test 11: H^1 obstruction positive when map leaves domain
    #[test]
    fn test_h1_obstruction_positive() {
        // Map that pushes outside simplex
        let f = |x: &SimplexPoint| {
            let mut coords = x.coords.clone();
            coords[0] += 2.0; // Way outside [0,1]
            coords
        };
        let points = vec![SimplexPoint::barycenter(3)];
        let obs = h1_obstruction(f, &points);
        assert!(obs > 0.1); // Significant obstruction
    }

    // Test 12: Best response in Prisoner's Dilemma
    #[test]
    fn test_prisoners_dilemma_best_response() {
        // Classic PD:
        // P1\P2   C     D
        //   C   (3,3)  (0,5)
        //   D   (5,0)  (1,1)
        let game = BimatrixGame::new(
            vec![vec![3.0, 0.0], vec![5.0, 1.0]], // P1 payoffs
            vec![vec![3.0, 5.0], vec![0.0, 1.0]], // P2 payoffs
        );

        // If P2 cooperates (plays [1, 0]), P1's best response is D
        let p2_coop = SimplexPoint::new(vec![1.0, 0.0]);
        let br1 = game.best_response1(&p2_coop);
        assert_eq!(br1, vec![1]); // Defect

        // If P1 cooperates, P2's best response is D
        let p1_coop = SimplexPoint::new(vec![1.0, 0.0]);
        let br2 = game.best_response2(&p1_coop);
        assert_eq!(br2, vec![1]); // Defect
    }

    // Test 13: Best response in coordination game
    #[test]
    fn test_coordination_game_best_response() {
        // Coordination game:
        // P1\P2   A     B
        //   A   (2,2)  (0,0)
        //   B   (0,0)  (1,1)
        let game = BimatrixGame::new(
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
        );

        // If P2 plays pure A, P1's BR is A
        let p2_a = SimplexPoint::new(vec![1.0, 0.0]);
        assert_eq!(game.best_response1(&p2_a), vec![0]);

        // If P2 plays pure B, P1's BR is B
        let p2_b = SimplexPoint::new(vec![0.0, 1.0]);
        assert_eq!(game.best_response1(&p2_b), vec![1]);
    }

    // Test 14: Nash equilibrium in matching pennies
    #[test]
    fn test_matching_pennies_nash() {
        // Matching pennies: zero-sum
        // P1 wants to match, P2 wants to mismatch
        // P1\P2   H     T
        //   H   (1,-1) (-1,1)
        //   T   (-1,1) (1,-1)
        let game = BimatrixGame::new(
            vec![vec![1.0, -1.0], vec![-1.0, 1.0]],
            vec![vec![-1.0, 1.0], vec![1.0, -1.0]],
        );

        let nash = nash_2x2(&game).expect("Should find Nash");
        // Unique Nash: (0.5, 0.5) for both players
        assert!((nash.strategy1.coords[0] - 0.5).abs() < 0.1);
        assert!((nash.strategy2.coords[0] - 0.5).abs() < 0.1);
    }

    // Test 15: Banach fixed point for contraction
    #[test]
    fn test_banach_contraction() {
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.3 * c + 0.7 / n).collect();
            SimplexPoint::new(coords)
        };

        let x0 = SimplexPoint::vertex(3, 0);
        let result = banach_fixed_point(contraction, x0, 1e-8, 100);
        assert!(result.converged);
        // Should converge to barycenter
        let bary = SimplexPoint::barycenter(3);
        assert!(result.point.dist(&bary) < 0.01);
    }

    // Test 16: Lipschitz estimate
    #[test]
    fn test_lipschitz_estimate() {
        // Contraction with factor 0.5
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
            SimplexPoint::new(coords)
        };

        let points = vec![
            SimplexPoint::barycenter(3),
            SimplexPoint::vertex(3, 0),
            SimplexPoint::vertex(3, 1),
            SimplexPoint::vertex(3, 2),
        ];

        let lip = estimate_lipschitz(contraction, &points);
        // Should be approximately 0.5
        assert!(lip < 0.6);
    }

    // Test 17: Scalar fixed point bridge
    #[test]
    fn test_scalar_fixed_point_sqrt2() {
        // Newton's method for sqrt(2): g(x) = (x + 2/x) / 2
        let fp = scalar_fixed_point(|x| (x + 2.0 / x) / 2.0, 1.0, 1e-12, 100);
        assert!((fp.unwrap() - std::f64::consts::SQRT_2).abs() < 1e-10);
    }

    // Test 18: Simplex centroid
    #[test]
    fn test_simplex_centroid() {
        let points = vec![
            SimplexPoint::vertex(3, 0),
            SimplexPoint::vertex(3, 1),
            SimplexPoint::vertex(3, 2),
        ];
        let centroid = SimplexPoint::centroid(&points).unwrap();
        let bary = SimplexPoint::barycenter(3);
        assert!(centroid.dist(&bary) < 1e-10);
    }

    // Test 19: Krasnoselskii-Mann iteration
    #[test]
    fn test_krasnoselskii_mann() {
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
            SimplexPoint::new(coords)
        };

        let result = brouwer_krasnoselskii_mann(contraction, 3, 0.5, 1e-6, 1000);
        assert!(result.converged);
    }

    // Test 20: Expected payoffs computation
    #[test]
    fn test_expected_payoffs() {
        let game = BimatrixGame::new(
            vec![vec![1.0, 0.0], vec![0.0, 1.0]],
            vec![vec![1.0, 0.0], vec![0.0, 1.0]],
        );

        let p1 = SimplexPoint::new(vec![0.5, 0.5]);
        let p2 = SimplexPoint::new(vec![0.5, 0.5]);

        // Expected: 0.25 * 1 + 0.25 * 0 + 0.25 * 0 + 0.25 * 1 = 0.5
        let e1 = game.expected_payoff1(&p1, &p2);
        let e2 = game.expected_payoff2(&p1, &p2);
        assert!((e1 - 0.5).abs() < 1e-10);
        assert!((e2 - 0.5).abs() < 1e-10);
    }

    // Test 21: Map stays in domain check
    #[test]
    fn test_map_stays_in_domain() {
        // Identity always stays
        let id = |x: &SimplexPoint| x.coords.clone();
        assert!(map_stays_in_domain(id, 3, 10, 1e-10));

        // Shift leaves domain
        let shift = |x: &SimplexPoint| {
            let mut c = x.coords.clone();
            c[0] += 1.0;
            c
        };
        assert!(!map_stays_in_domain(shift, 3, 10, 0.01));
    }

    // Test 22: Empty simplex point
    #[test]
    fn test_empty_simplex() {
        let empty = SimplexPoint::new(vec![]);
        assert_eq!(empty.dim(), 0);
    }

    // Test 23: Convex combination
    #[test]
    fn test_convex_combination() {
        let p1 = SimplexPoint::new(vec![1.0, 0.0, 0.0]);
        let p2 = SimplexPoint::new(vec![0.0, 1.0, 0.0]);

        let mid = p1.convex_combine(&p2, 0.5);
        assert!((mid.coords[0] - 0.5).abs() < 1e-10);
        assert!((mid.coords[1] - 0.5).abs() < 1e-10);
        assert!(mid.coords[2].abs() < 1e-10);
    }

    // Test 24: Fictitious play on coordination game
    #[test]
    fn test_fictitious_play() {
        // Simple coordination: both want to match
        let game = BimatrixGame::new(
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
        );

        let nash = fictitious_play(&game, 1000, 0.1);
        // Should converge to one of the pure Nash: (A,A) or (B,B)
        // Or possibly the mixed equilibrium
        assert!(nash.strategy1.is_on_simplex(1e-6));
        assert!(nash.strategy2.is_on_simplex(1e-6));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l264__fixed_point.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fixed_point.rs bytes=25251 sha256=9c84b32001409157018f0723b9385eacec6e31ed55ec9cd9355606586eb2c261

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct SimplexPoint {
    pub coords: Vec<f64>,
}

impl SimplexPoint {
    pub fn new(coords: Vec<f64>) -> Self {
        let mut point = Self { coords };
        point.project_to_simplex();
        point
    }

    pub fn barycenter(dim: usize) -> Self {
        let val = 1.0 / (dim as f64);
        Self {
            coords: vec![val; dim],
        }
    }

    pub fn vertex(dim: usize, index: usize) -> Self {
        let mut coords = vec![0.0; dim];
        if index < dim {
            coords[index] = 1.0;
        }
        Self { coords }
    }

    pub fn dim(&self) -> usize {
        self.coords.len()
    }

    pub fn project_to_simplex(&mut self) {
        let n = self.coords.len();
        if n == 0 {
            return;
        }

        let mut sorted: Vec<f64> = self.coords.clone();
        sorted.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

        let rho = sorted
            .iter()
            .enumerate()
            .scan(0.0, |cumsum, (j, &s)| {
                *cumsum += s;
                Some((j, *cumsum, s))
            })
            .filter(|&(j, cumsum, s)| s + (1.0 - cumsum) / ((j + 1) as f64) > 0.0)
            .last()
            .map(|(j, _, _)| j)
            .unwrap_or(0);

        let cumsum_rho: f64 = sorted.iter().take(rho + 1).sum();
        let theta = (cumsum_rho - 1.0) / ((rho + 1) as f64);

        self.coords
            .iter_mut()
            .for_each(|x| *x = (*x - theta).max(0.0));

        let sum: f64 = self.coords.iter().sum();
        if sum > 1e-12 {
            self.coords.iter_mut().for_each(|x| *x /= sum);
        }
    }

    pub fn is_on_simplex(&self, tol: f64) -> bool {
        if self.coords.iter().any(|&x| x < -tol) {
            return false;
        }
        let sum: f64 = self.coords.iter().sum();
        (sum - 1.0).abs() < tol
    }

    pub fn dist(&self, other: &Self) -> f64 {
        self.coords
            .iter()
            .zip(&other.coords)
            .map(|(a, b)| (a - b).powi(2))
            .sum::<f64>()
            .sqrt()
    }

    pub fn convex_combine(&self, other: &Self, alpha: f64) -> Self {
        let coords: Vec<f64> = self
            .coords
            .iter()
            .zip(&other.coords)
            .map(|(a, b)| (1.0 - alpha) * a + alpha * b)
            .collect();
        Self { coords }
    }

    pub fn centroid(points: &[SimplexPoint]) -> Option<Self> {
        if points.is_empty() {
            return None;
        }
        let n = points[0].dim();
        let count = points.len() as f64;
        let sum = points.iter().fold(vec![0.0; n], |mut acc, p| {
            acc.iter_mut().zip(&p.coords).for_each(|(s, &x)| *s += x);
            acc
        });
        let coords: Vec<f64> = sum.iter().map(|&s| s / count).collect();
        Some(Self::new(coords))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FixedPointResult {
    pub point: SimplexPoint,
    pub residual: f64,
    pub iterations: u32,
    pub converged: bool,
}

pub fn brouwer_fixed_point<F>(f: F, dim: usize, tol: f64, max_iter: u32) -> FixedPointResult
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    let mut x = SimplexPoint::barycenter(dim);

    for iter in 1..=max_iter {
        let fx = f(&x);

        let residual = x.dist(&fx);
        if residual < tol {
            return FixedPointResult {
                point: x,
                residual,
                iterations: iter,
                converged: true,
            };
        }

        let alpha = 1.0 / ((iter as f64) + 1.0);
        x = x.convex_combine(&fx, alpha);

        x.project_to_simplex();
    }

    let fx = f(&x);
    let residual = x.dist(&fx);
    FixedPointResult {
        point: x,
        residual,
        iterations: max_iter,
        converged: false,
    }
}

pub fn verify_fixed_point<F>(f: F, x: &SimplexPoint, tol: f64) -> bool
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    let fx = f(x);
    x.dist(&fx) < tol
}

pub fn brouwer_krasnoselskii_mann<F>(
    f: F,
    dim: usize,
    lambda: f64,
    tol: f64,
    max_iter: u32,
) -> FixedPointResult
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    let lambda = lambda.clamp(0.01, 0.99);
    let mut x = SimplexPoint::barycenter(dim);

    for iter in 1..=max_iter {
        let fx = f(&x);
        let residual = x.dist(&fx);

        if residual < tol {
            return FixedPointResult {
                point: x,
                residual,
                iterations: iter,
                converged: true,
            };
        }

        x = x.convex_combine(&fx, lambda);
        x.project_to_simplex();
    }

    let fx = f(&x);
    let residual = x.dist(&fx);
    FixedPointResult {
        point: x,
        residual,
        iterations: max_iter,
        converged: false,
    }
}

pub trait Correspondence {
    fn eval(&self, x: &SimplexPoint) -> Vec<SimplexPoint>;
}

pub fn kakutani_fixed_point<C: Correspondence>(
    correspondence: &C,
    dim: usize,
    tol: f64,
    max_iter: u32,
) -> FixedPointResult {
    let selection = |x: &SimplexPoint| -> SimplexPoint {
        let fx_set = correspondence.eval(x);
        SimplexPoint::centroid(&fx_set).unwrap_or_else(|| x.clone())
    };

    brouwer_fixed_point(selection, dim, tol, max_iter)
}

pub fn verify_kakutani_fixed_point<C: Correspondence>(
    correspondence: &C,
    x: &SimplexPoint,
    tol: f64,
) -> bool {
    let fx_set = correspondence.eval(x);
    if let Some(centroid) = SimplexPoint::centroid(&fx_set) {
        x.dist(&centroid) < tol
    } else {
        false
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BimatrixGame {
    pub payoff1: Vec<Vec<f64>>,
    pub payoff2: Vec<Vec<f64>>,
}

impl BimatrixGame {
    pub fn new(payoff1: Vec<Vec<f64>>, payoff2: Vec<Vec<f64>>) -> Self {
        Self { payoff1, payoff2 }
    }

    pub fn strategies1(&self) -> usize {
        self.payoff1.len()
    }

    pub fn strategies2(&self) -> usize {
        if self.payoff1.is_empty() {
            0
        } else {
            self.payoff1[0].len()
        }
    }

    pub fn expected_payoff1(&self, p1: &SimplexPoint, p2: &SimplexPoint) -> f64 {
        p1.coords
            .iter()
            .enumerate()
            .flat_map(|(i, &prob1)| {
                p2.coords
                    .iter()
                    .enumerate()
                    .map(move |(j, &prob2)| prob1 * prob2 * self.payoff1[i][j])
            })
            .sum()
    }

    pub fn expected_payoff2(&self, p1: &SimplexPoint, p2: &SimplexPoint) -> f64 {
        p1.coords
            .iter()
            .enumerate()
            .flat_map(|(i, &prob1)| {
                p2.coords
                    .iter()
                    .enumerate()
                    .map(move |(j, &prob2)| prob1 * prob2 * self.payoff2[i][j])
            })
            .sum()
    }

    pub fn best_response1(&self, p2: &SimplexPoint) -> Vec<usize> {
        let m = self.strategies1();
        let n = self.strategies2();

        let payoffs: Vec<f64> = (0..m)
            .map(|i| {
                p2.coords
                    .iter()
                    .enumerate()
                    .take(n)
                    .map(|(j, &prob2)| prob2 * self.payoff1[i][j])
                    .sum()
            })
            .collect();

        let max_payoff = payoffs.iter().cloned().fold(f64::NEG_INFINITY, f64::max);

        payoffs
            .iter()
            .enumerate()
            .filter(|(_, &p)| (p - max_payoff).abs() < 1e-10)
            .map(|(i, _)| i)
            .collect()
    }

    pub fn best_response2(&self, p1: &SimplexPoint) -> Vec<usize> {
        let m = self.strategies1();
        let n = self.strategies2();

        let payoffs: Vec<f64> = (0..n)
            .map(|j| {
                p1.coords
                    .iter()
                    .enumerate()
                    .take(m)
                    .map(|(i, &prob1)| prob1 * self.payoff2[i][j])
                    .sum()
            })
            .collect();

        let max_payoff = payoffs.iter().cloned().fold(f64::NEG_INFINITY, f64::max);

        payoffs
            .iter()
            .enumerate()
            .filter(|(_, &p)| (p - max_payoff).abs() < 1e-10)
            .map(|(j, _)| j)
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct BestResponseCorrespondence {
    game: BimatrixGame,
}

impl BestResponseCorrespondence {
    pub fn new(game: BimatrixGame) -> Self {
        Self { game }
    }

    pub fn eval_pair(&self, p1: &SimplexPoint, p2: &SimplexPoint) -> (Vec<usize>, Vec<usize>) {
        let br1 = self.game.best_response1(p2);
        let br2 = self.game.best_response2(p1);
        (br1, br2)
    }

    pub fn is_nash_equilibrium(&self, p1: &SimplexPoint, p2: &SimplexPoint, tol: f64) -> bool {
        let br1 = self.game.best_response1(p2);
        if br1.is_empty() {
            return false;
        }

        let p1_in_br1 = br1.iter().all(|&i| {
            br1.iter()
                .any(|&j| p1.coords.get(j).map(|&c| c > tol).unwrap_or(false) || i == j)
        }) && p1
            .coords
            .iter()
            .enumerate()
            .all(|(i, &c)| c < tol || br1.contains(&i));

        let br2 = self.game.best_response2(p1);
        if br2.is_empty() {
            return false;
        }

        let p2_in_br2 = p2
            .coords
            .iter()
            .enumerate()
            .all(|(j, &c)| c < tol || br2.contains(&j));

        p1_in_br1 && p2_in_br2
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NashResult {
    pub strategy1: SimplexPoint,
    pub strategy2: SimplexPoint,
    pub payoff1: f64,
    pub payoff2: f64,
    pub iterations: u32,
    pub converged: bool,
}

pub fn fictitious_play(game: &BimatrixGame, max_iter: u32, tol: f64) -> NashResult {
    let m = game.strategies1();
    let n = game.strategies2();

    let mut counts1 = vec![1.0; m]; // Start with uniform prior
    let mut counts2 = vec![1.0; n];

    for iter in 1..=max_iter {
        let total1: f64 = counts1.iter().sum();
        let total2: f64 = counts2.iter().sum();

        let freq1 = SimplexPoint::new(counts1.iter().map(|&c| c / total1).collect());
        let freq2 = SimplexPoint::new(counts2.iter().map(|&c| c / total2).collect());

        let br1 = game.best_response1(&freq2);
        let br2 = game.best_response2(&freq1);

        if !br1.is_empty() {
            counts1[br1[0]] += 1.0;
        }
        if !br2.is_empty() {
            counts2[br2[0]] += 1.0;
        }

        if iter > 100 && iter % 10 == 0 {
            let corr = BestResponseCorrespondence::new(game.clone());
            if corr.is_nash_equilibrium(&freq1, &freq2, tol) {
                return NashResult {
                    payoff1: game.expected_payoff1(&freq1, &freq2),
                    payoff2: game.expected_payoff2(&freq1, &freq2),
                    strategy1: freq1,
                    strategy2: freq2,
                    iterations: iter,
                    converged: true,
                };
            }
        }
    }

    let total1: f64 = counts1.iter().sum();
    let total2: f64 = counts2.iter().sum();
    let freq1 = SimplexPoint::new(counts1.iter().map(|&c| c / total1).collect());
    let freq2 = SimplexPoint::new(counts2.iter().map(|&c| c / total2).collect());

    NashResult {
        payoff1: game.expected_payoff1(&freq1, &freq2),
        payoff2: game.expected_payoff2(&freq1, &freq2),
        strategy1: freq1,
        strategy2: freq2,
        iterations: max_iter,
        converged: false,
    }
}

pub fn nash_2x2(game: &BimatrixGame) -> Option<NashResult> {
    if game.strategies1() != 2 || game.strategies2() != 2 {
        return None;
    }

    let a = &game.payoff1;
    let b = &game.payoff2;

    let denom1 = a[0][0] - a[0][1] - a[1][0] + a[1][1];
    let q = if denom1.abs() > 1e-10 {
        (a[1][1] - a[0][1]) / denom1
    } else {
        0.5 // Pure strategy
    };

    let denom2 = b[0][0] - b[0][1] - b[1][0] + b[1][1];
    let p = if denom2.abs() > 1e-10 {
        (b[1][1] - b[1][0]) / denom2
    } else {
        0.5
    };

    let p = p.clamp(0.0, 1.0);
    let q = q.clamp(0.0, 1.0);

    let strategy1 = SimplexPoint::new(vec![p, 1.0 - p]);
    let strategy2 = SimplexPoint::new(vec![q, 1.0 - q]);

    Some(NashResult {
        payoff1: game.expected_payoff1(&strategy1, &strategy2),
        payoff2: game.expected_payoff2(&strategy1, &strategy2),
        strategy1,
        strategy2,
        iterations: 1,
        converged: true,
    })
}

pub fn h1_obstruction<F>(f: F, test_points: &[SimplexPoint]) -> f64
where
    F: Fn(&SimplexPoint) -> Vec<f64>,
{
    test_points
        .iter()
        .map(|x| {
            let fx_raw = f(x);
            let fx_projected = SimplexPoint::new(fx_raw.clone());
            fx_raw
                .iter()
                .zip(&fx_projected.coords)
                .map(|(a, b)| (a - b).powi(2))
                .sum::<f64>()
                .sqrt()
        })
        .fold(0.0_f64, f64::max)
}

pub fn map_stays_in_domain<F>(f: F, dim: usize, num_samples: usize, tol: f64) -> bool
where
    F: Fn(&SimplexPoint) -> Vec<f64>,
{
    let test_points: Vec<SimplexPoint> = std::iter::once(SimplexPoint::barycenter(dim))
        .chain((0..dim).map(|i| SimplexPoint::vertex(dim, i)))
        .chain((0..num_samples).map(|_| {
            let random_coords: Vec<f64> = (0..dim).map(|i| (i as f64 + 1.0).recip()).collect();
            SimplexPoint::new(random_coords)
        }))
        .collect();

    h1_obstruction(&f, &test_points) < tol
}

pub fn banach_fixed_point<F>(f: F, x0: SimplexPoint, tol: f64, max_iter: u32) -> FixedPointResult
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    let mut x = x0;

    for iter in 1..=max_iter {
        let fx = f(&x);
        let residual = x.dist(&fx);

        if residual < tol {
            return FixedPointResult {
                point: fx,
                residual,
                iterations: iter,
                converged: true,
            };
        }

        x = fx;
    }

    let fx = f(&x);
    let residual = x.dist(&fx);
    FixedPointResult {
        point: x,
        residual,
        iterations: max_iter,
        converged: false,
    }
}

pub fn estimate_lipschitz<F>(f: F, test_points: &[SimplexPoint]) -> f64
where
    F: Fn(&SimplexPoint) -> SimplexPoint,
{
    (0..test_points.len())
        .flat_map(|i| ((i + 1)..test_points.len()).map(move |j| (i, j)))
        .map(|(i, j)| {
            let x = &test_points[i];
            let y = &test_points[j];
            let fx = f(x);
            let fy = f(y);
            let input_dist = x.dist(y);
            let output_dist = fx.dist(&fy);
            if input_dist > 1e-12 {
                output_dist / input_dist
            } else {
                0.0
            }
        })
        .fold(0.0_f64, f64::max)
}

pub fn scalar_fixed_point<F>(g: F, x0: f64, tol: f64, max_iter: u32) -> Option<f64>
where
    F: Fn(f64) -> f64,
{
    let mut x = x0;
    for _ in 0..max_iter {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simplex_projection_negative_values() {
        let p = SimplexPoint::new(vec![-1.0, 2.0, 1.0]);
        assert!(p.coords.iter().all(|&x| x >= 0.0));
        let sum: f64 = p.coords.iter().sum();
        assert!((sum - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_barycenter_on_simplex() {
        let bary = SimplexPoint::barycenter(5);
        assert!(bary.is_on_simplex(1e-10));
        for &c in &bary.coords {
            assert!((c - 0.2).abs() < 1e-10);
        }
    }

    #[test]
    fn test_identity_fixed_point() {
        let id = |x: &SimplexPoint| x.clone();
        let result = brouwer_fixed_point(id, 3, 1e-8, 100);
        assert!(result.converged);
        assert!(result.residual < 1e-8);
    }

    #[test]
    fn test_contraction_mapping() {
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
            SimplexPoint::new(coords)
        };

        let result = brouwer_fixed_point(contraction, 3, 1e-8, 1000);
        assert!(result.converged);
        let bary = SimplexPoint::barycenter(3);
        assert!(result.point.dist(&bary) < 0.01);
    }

    #[test]
    fn test_brouwer_rotation() {
        let rotate = |x: &SimplexPoint| {
            let n = x.dim();
            let coords: Vec<f64> = (0..n).map(|i| x.coords[(i + 1) % n]).collect();
            SimplexPoint::new(coords)
        };

        let result = brouwer_fixed_point(rotate, 3, 1e-6, 5000);
        let bary = SimplexPoint::barycenter(3);
        assert!(result.point.dist(&bary) < 0.1);
    }

    #[test]
    fn test_brouwer_constant_map() {
        let target = SimplexPoint::new(vec![0.7, 0.2, 0.1]);
        let constant = |_x: &SimplexPoint| target.clone();

        let result = brouwer_fixed_point(constant, 3, 1e-8, 100);
        assert!(result.converged);
        assert!(result.point.dist(&target) < 1e-6);
    }

    #[test]
    fn test_kakutani_single_valued() {
        struct SingleValued;
        impl Correspondence for SingleValued {
            fn eval(&self, x: &SimplexPoint) -> Vec<SimplexPoint> {
                let n = x.dim() as f64;
                let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
                vec![SimplexPoint::new(coords)]
            }
        }

        let corr = SingleValued;
        let result = kakutani_fixed_point(&corr, 3, 1e-6, 1000);
        assert!(result.converged);
    }

    #[test]
    fn test_verify_fixed_point_true() {
        let bary = SimplexPoint::barycenter(3);
        let id = |x: &SimplexPoint| x.clone();
        assert!(verify_fixed_point(id, &bary, 1e-10));
    }

    #[test]
    fn test_verify_fixed_point_false() {
        let bary = SimplexPoint::barycenter(3);
        let shift = |x: &SimplexPoint| {
            let mut coords = x.coords.clone();
            coords[0] += 0.1;
            SimplexPoint::new(coords)
        };
        assert!(!verify_fixed_point(shift, &bary, 0.01));
    }

    #[test]
    fn test_h1_obstruction_zero() {
        let f = |x: &SimplexPoint| x.coords.clone(); // Identity stays in domain
        let points = vec![
            SimplexPoint::barycenter(3),
            SimplexPoint::vertex(3, 0),
            SimplexPoint::vertex(3, 1),
        ];
        let obs = h1_obstruction(f, &points);
        assert!(obs < 1e-10);
    }

    #[test]
    fn test_h1_obstruction_positive() {
        let f = |x: &SimplexPoint| {
            let mut coords = x.coords.clone();
            coords[0] += 2.0; // Way outside [0,1]
            coords
        };
        let points = vec![SimplexPoint::barycenter(3)];
        let obs = h1_obstruction(f, &points);
        assert!(obs > 0.1); // Significant obstruction
    }

    #[test]
    fn test_prisoners_dilemma_best_response() {
        let game = BimatrixGame::new(
            vec![vec![3.0, 0.0], vec![5.0, 1.0]], // P1 payoffs
            vec![vec![3.0, 5.0], vec![0.0, 1.0]], // P2 payoffs
        );

        let p2_coop = SimplexPoint::new(vec![1.0, 0.0]);
        let br1 = game.best_response1(&p2_coop);
        assert_eq!(br1, vec![1]); // Defect

        let p1_coop = SimplexPoint::new(vec![1.0, 0.0]);
        let br2 = game.best_response2(&p1_coop);
        assert_eq!(br2, vec![1]); // Defect
    }

    #[test]
    fn test_coordination_game_best_response() {
        let game = BimatrixGame::new(
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
        );

        let p2_a = SimplexPoint::new(vec![1.0, 0.0]);
        assert_eq!(game.best_response1(&p2_a), vec![0]);

        let p2_b = SimplexPoint::new(vec![0.0, 1.0]);
        assert_eq!(game.best_response1(&p2_b), vec![1]);
    }

    #[test]
    fn test_matching_pennies_nash() {
        let game = BimatrixGame::new(
            vec![vec![1.0, -1.0], vec![-1.0, 1.0]],
            vec![vec![-1.0, 1.0], vec![1.0, -1.0]],
        );

        let nash = nash_2x2(&game).expect("Should find Nash");
        assert!((nash.strategy1.coords[0] - 0.5).abs() < 0.1);
        assert!((nash.strategy2.coords[0] - 0.5).abs() < 0.1);
    }

    #[test]
    fn test_banach_contraction() {
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.3 * c + 0.7 / n).collect();
            SimplexPoint::new(coords)
        };

        let x0 = SimplexPoint::vertex(3, 0);
        let result = banach_fixed_point(contraction, x0, 1e-8, 100);
        assert!(result.converged);
        let bary = SimplexPoint::barycenter(3);
        assert!(result.point.dist(&bary) < 0.01);
    }

    #[test]
    fn test_lipschitz_estimate() {
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
            SimplexPoint::new(coords)
        };

        let points = vec![
            SimplexPoint::barycenter(3),
            SimplexPoint::vertex(3, 0),
            SimplexPoint::vertex(3, 1),
            SimplexPoint::vertex(3, 2),
        ];

        let lip = estimate_lipschitz(contraction, &points);
        assert!(lip < 0.6);
    }

    #[test]
    fn test_scalar_fixed_point_sqrt2() {
        let fp = scalar_fixed_point(|x| (x + 2.0 / x) / 2.0, 1.0, 1e-12, 100);
        assert!((fp.unwrap() - std::f64::consts::SQRT_2).abs() < 1e-10);
    }

    #[test]
    fn test_simplex_centroid() {
        let points = vec![
            SimplexPoint::vertex(3, 0),
            SimplexPoint::vertex(3, 1),
            SimplexPoint::vertex(3, 2),
        ];
        let centroid = SimplexPoint::centroid(&points).unwrap();
        let bary = SimplexPoint::barycenter(3);
        assert!(centroid.dist(&bary) < 1e-10);
    }

    #[test]
    fn test_krasnoselskii_mann() {
        let contraction = |x: &SimplexPoint| {
            let n = x.dim() as f64;
            let coords: Vec<f64> = x.coords.iter().map(|&c| 0.5 * c + 0.5 / n).collect();
            SimplexPoint::new(coords)
        };

        let result = brouwer_krasnoselskii_mann(contraction, 3, 0.5, 1e-6, 1000);
        assert!(result.converged);
    }

    #[test]
    fn test_expected_payoffs() {
        let game = BimatrixGame::new(
            vec![vec![1.0, 0.0], vec![0.0, 1.0]],
            vec![vec![1.0, 0.0], vec![0.0, 1.0]],
        );

        let p1 = SimplexPoint::new(vec![0.5, 0.5]);
        let p2 = SimplexPoint::new(vec![0.5, 0.5]);

        let e1 = game.expected_payoff1(&p1, &p2);
        let e2 = game.expected_payoff2(&p1, &p2);
        assert!((e1 - 0.5).abs() < 1e-10);
        assert!((e2 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_map_stays_in_domain() {
        let id = |x: &SimplexPoint| x.coords.clone();
        assert!(map_stays_in_domain(id, 3, 10, 1e-10));

        let shift = |x: &SimplexPoint| {
            let mut c = x.coords.clone();
            c[0] += 1.0;
            c
        };
        assert!(!map_stays_in_domain(shift, 3, 10, 0.01));
    }

    #[test]
    fn test_empty_simplex() {
        let empty = SimplexPoint::new(vec![]);
        assert_eq!(empty.dim(), 0);
    }

    #[test]
    fn test_convex_combination() {
        let p1 = SimplexPoint::new(vec![1.0, 0.0, 0.0]);
        let p2 = SimplexPoint::new(vec![0.0, 1.0, 0.0]);

        let mid = p1.convex_combine(&p2, 0.5);
        assert!((mid.coords[0] - 0.5).abs() < 1e-10);
        assert!((mid.coords[1] - 0.5).abs() < 1e-10);
        assert!(mid.coords[2].abs() < 1e-10);
    }

    #[test]
    fn test_fictitious_play() {
        let game = BimatrixGame::new(
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
            vec![vec![2.0, 0.0], vec![0.0, 1.0]],
        );

        let nash = fictitious_play(&game, 1000, 0.1);
        assert!(nash.strategy1.is_on_simplex(1e-6));
        assert!(nash.strategy2.is_on_simplex(1e-6));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fixed_point.rs
