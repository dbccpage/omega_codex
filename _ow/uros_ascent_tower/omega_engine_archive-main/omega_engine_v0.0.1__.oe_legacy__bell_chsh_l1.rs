
use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct RingGraph {
    pub n: usize,
}

impl RingGraph {
    pub fn new(n: usize) -> Self {
        assert!(n >= 3, "Ring requires n >= 3, got {n}");
        assert!(n % 2 == 1, "Bell test requires odd ring, got n={n}");
        RingGraph { n }
    }

    pub fn new_any(n: usize) -> Self {
        assert!(n >= 3, "Ring requires n >= 3, got {n}");
        RingGraph { n }
    }

    pub fn edges(&self) -> Vec<(usize, usize)> {
        (0..self.n).map(|i| (i, (i + 1) % self.n)).collect()
    }
}

#[derive(Debug, Clone)]
pub struct Section {
    pub values: Vec<f64>,
}

impl Section {
    pub fn optimal_frustrated(n: usize) -> Self {
        let mut values = vec![1.0; n];
        values[n - 1] = -1.0;
        Section { values }
    }

    pub fn alternating(n: usize) -> Self {
        let values = (0..n)
            .map(|i| if i % 2 == 0 { 1.0 } else { -1.0 })
            .collect();
        Section { values }
    }
}

pub fn l1_coboundary_norm(ring: &RingGraph, section: &Section) -> f64 {
    ring.edges()
        .iter()
        .map(|&(a, b)| (section.values[b] - section.values[a]).abs())
        .sum()
}

pub fn domain_wall_count(ring: &RingGraph, section: &Section) -> f64 {
    l1_coboundary_norm(ring, section) / 2.0
}

pub fn correlation_l1(ring: &RingGraph, section: &Section, angle_a: f64, angle_b: f64) -> f64 {
    let n = ring.n;

    let l1_norm = l1_coboundary_norm(ring, section);
    let n_walls = l1_norm / 2.0;

    let node_a = ((angle_a / (2.0 * PI)) * n as f64).round() as usize % n;
    let node_b = ((angle_b / (2.0 * PI)) * n as f64).round() as usize % n;

    let phase_diff = 2.0 * PI * (node_a as f64 - node_b as f64) / n as f64;
    let projected_dot = phase_diff.cos();

    let correction = if n > 0 {
        n_walls / (n as f64 * PI)
    } else {
        0.0
    };

    projected_dot * (1.0 - correction)
}

#[derive(Debug, Clone)]
pub struct ChshResult {
    pub n: usize,
    pub chsh: f64,
    pub deviation: f64,
    pub violates_classical: bool,
    pub l1_norm: f64,
    pub per_edge_defect: f64,
}

pub fn compute_chsh(ring: &RingGraph, section: &Section) -> f64 {
    let a1 = 0.0;
    let a2 = PI / 2.0;
    let b1 = PI / 4.0;
    let b2 = -PI / 4.0;

    let e11 = correlation_l1(ring, section, a1, b1);
    let e12 = correlation_l1(ring, section, a1, b2);
    let e21 = correlation_l1(ring, section, a2, b1);
    let e22 = correlation_l1(ring, section, a2, b2);

    (e11 + e12 + e21 - e22).abs()
}

pub fn run_chsh_single(n: usize) -> ChshResult {
    let ring = RingGraph::new(n);
    let section = Section::optimal_frustrated(n);
    let chsh = compute_chsh(&ring, &section);
    let tsirelson = 2.0 * 2.0_f64.sqrt();
    let l1_norm = l1_coboundary_norm(&ring, &section);

    ChshResult {
        n,
        chsh,
        deviation: (chsh - tsirelson).abs(),
        violates_classical: chsh > 2.0,
        l1_norm,
        per_edge_defect: l1_norm / n as f64,
    }
}

#[derive(Debug, Clone)]
pub struct ChshTestSuite {
    pub results: Vec<ChshResult>,
    pub all_violate_classical: bool,
    pub large_n_converges: bool,
    pub none_exceed_tsirelson: bool,
    pub monotone_increasing: bool,
    pub finite_size_scaling: bool,
}

pub fn run_chsh_test_suite() -> ChshTestSuite {
    let test_sizes = vec![5, 7, 9, 11, 13, 15, 21, 31, 51, 101, 201, 501, 1001];
    let tsirelson = 2.0 * 2.0_f64.sqrt();

    let results: Vec<ChshResult> = test_sizes.iter().map(|&n| run_chsh_single(n)).collect();

    let all_violate_classical = results.iter().all(|r| r.violates_classical);

    let large_n_converges = results
        .iter()
        .filter(|r| r.n >= 201)
        .all(|r| r.deviation < 0.01);

    let none_exceed_tsirelson = results.iter().all(|r| r.chsh <= tsirelson + 1e-10);

    let monotone_increasing = results.windows(2).all(|w| w[1].chsh >= w[0].chsh - 1e-12);

    let large_n: Vec<(f64, f64)> = results
        .iter()
        .filter(|r| r.n >= 15)
        .map(|r| (r.n as f64, r.deviation))
        .collect();

    let finite_size_scaling = if large_n.is_empty() {
        true
    } else {
        let scaled: Vec<f64> = large_n.iter().map(|(n, dev)| n * dev).collect();
        let mean_scaled: f64 = scaled.iter().sum::<f64>() / scaled.len() as f64;
        scaled.iter().all(|&s| {
            let ratio = s / mean_scaled;
            ratio > 0.5 && ratio < 2.0
        })
    };

    ChshTestSuite {
        results,
        all_violate_classical,
        large_n_converges,
        none_exceed_tsirelson,
        monotone_increasing,
        finite_size_scaling,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TSIRELSON: f64 = 2.0 * std::f64::consts::SQRT_2;

    #[test]
    fn test_ring_construction() {
        let ring = RingGraph::new(5);
        assert_eq!(ring.n, 5);
        assert_eq!(ring.edges().len(), 5);
        for (i, (a, b)) in ring.edges().iter().enumerate() {
            assert_eq!(*a, i);
            assert_eq!(*b, (i + 1) % 5);
        }
    }

    #[test]
    fn test_optimal_frustrated_section() {
        let section = Section::optimal_frustrated(5);
        assert_eq!(section.values, vec![1.0, 1.0, 1.0, 1.0, -1.0]);
    }

    #[test]
    fn test_l1_coboundary_norm_frustrated() {
        let ring = RingGraph::new(5);
        let section = Section::optimal_frustrated(5);
        let norm = l1_coboundary_norm(&ring, &section);
        assert!(
            (norm - 4.0).abs() < 1e-10,
            "Expected norm = 4.0, got {norm}"
        );
    }

    #[test]
    fn test_domain_wall_count() {
        let ring = RingGraph::new(7);
        let section = Section::optimal_frustrated(7);
        let walls = domain_wall_count(&ring, &section);
        assert!(
            (walls - 2.0).abs() < 1e-10,
            "Expected 2 domain walls, got {walls}"
        );
    }

    #[test]
    fn test_chsh_violates_classical() {
        for n in [5, 7, 9, 11, 13] {
            let result = run_chsh_single(n);
            assert!(
                result.violates_classical,
                "CHSH must violate classical bound for N={}: got S={:.6}",
                n, result.chsh
            );
        }
    }

    #[test]
    fn test_chsh_below_tsirelson() {
        for n in [5, 7, 9, 11, 13, 15, 21, 31, 51, 101] {
            let result = run_chsh_single(n);
            assert!(
                result.chsh <= TSIRELSON + 1e-10,
                "CHSH exceeds Tsirelson bound for N={}: S={:.6} > {:.6}",
                n,
                result.chsh,
                TSIRELSON
            );
        }
    }

    #[test]
    fn test_chsh_monotone_increasing() {
        let sizes = [5, 7, 9, 11, 13, 15, 21, 31];
        let results: Vec<ChshResult> = sizes.iter().map(|&n| run_chsh_single(n)).collect();
        for w in results.windows(2) {
            assert!(
                w[1].chsh >= w[0].chsh - 1e-12,
                "CHSH non-monotonic: S({})={:.6} < S({})={:.6}",
                w[1].n,
                w[1].chsh,
                w[0].n,
                w[0].chsh
            );
        }
    }

    #[test]
    fn test_large_n_convergence() {
        let result = run_chsh_single(201);
        assert!(
            result.deviation < 0.01,
            "Large-N convergence failed for N=201: deviation={:.6}",
            result.deviation
        );
    }

    #[test]
    fn test_finite_size_scaling() {
        let sizes = [15, 21, 31, 51, 101];
        let scaled: Vec<f64> = sizes
            .iter()
            .map(|&n| {
                let r = run_chsh_single(n);
                n as f64 * r.deviation
            })
            .collect();

        let mean = scaled.iter().sum::<f64>() / scaled.len() as f64;
        for (i, &s) in scaled.iter().enumerate() {
            let ratio = s / mean;
            assert!(
                ratio > 0.5 && ratio < 2.0,
                "Finite-size scaling broken at N={}: N*dev={:.4}, mean={:.4}",
                sizes[i],
                s,
                mean
            );
        }
    }

    #[test]
    fn test_full_suite() {
        let suite = run_chsh_test_suite();
        assert!(
            suite.all_violate_classical,
            "Some rings fail to violate classical bound"
        );
        assert!(suite.large_n_converges, "Large-N convergence failed");
        assert!(
            suite.none_exceed_tsirelson,
            "Some rings exceed Tsirelson bound"
        );
        assert!(suite.monotone_increasing, "CHSH values not monotone");
        assert!(suite.finite_size_scaling, "Finite-size scaling broken");
    }

    #[test]
    fn test_correlation_symmetry() {
        let ring = RingGraph::new(11);
        let section = Section::optimal_frustrated(11);
        let e_ab = correlation_l1(&ring, &section, 0.0, PI / 4.0);
        let e_ba = correlation_l1(&ring, &section, PI / 4.0, 0.0);
        assert!(
            (e_ab - e_ba).abs() < 1e-10,
            "Correlation not symmetric: E(a,b)={e_ab:.6}, E(b,a)={e_ba:.6}"
        );
    }
}
