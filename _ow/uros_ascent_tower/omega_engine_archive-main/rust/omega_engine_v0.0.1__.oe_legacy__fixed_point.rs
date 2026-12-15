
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
