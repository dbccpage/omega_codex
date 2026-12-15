
use crate::ascent::algebra::lambdas::l028::coboundary::{
    betti_number, coboundary_matrix, CoboundaryNorm, FinitePoset, Section, Simplex,
};
use nalgebra::DMatrix;
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct DivisorComplex {
    pub n: u64,
    pub divisors: Vec<u64>,
    pub covering_edges: Vec<(u64, u64)>,
}

#[derive(Debug, Clone)]
pub struct PrimalityVerdict {
    pub n: u64,
    pub betti_1: usize,
    pub l1_norm: f64,
    pub num_divisors: usize,
    pub num_covering_edges: usize,
    pub regge_functional: usize,
    pub is_prime: bool,
}

#[derive(Debug, Clone)]
pub struct ShorL1Analysis {
    pub n: u64,
    pub base: u64,
    pub period: Option<u64>,
    pub holonomy: f64,
    pub full_fermat_period: bool,
}

fn divisors_of(n: u64) -> Vec<u64> {
    let sqrt_n = (n as f64).sqrt() as u64;
    let small: Vec<u64> = (1..=sqrt_n).filter(|&d| n % d == 0).collect();
    let mut all: Vec<u64> = small
        .iter()
        .flat_map(|&d| {
            let complement = n / d;
            match d == complement {
                true => vec![d],
                false => vec![d, complement],
            }
        })
        .collect();
    all.sort_unstable();
    all.dedup();
    all
}

fn trial_is_prime(n: u64) -> bool {
    match n {
        0 | 1 => false,
        2 => true,
        n if n % 2 == 0 => false,
        n => {
            let sqrt_n = (n as f64).sqrt() as u64;
            (3..=sqrt_n).step_by(2).all(|i| n % i != 0)
        }
    }
}

fn covering_edges(divisors: &[u64], _n: u64) -> Vec<(u64, u64)> {
    divisors
        .iter()
        .flat_map(|&d1| {
            divisors
                .iter()
                .filter(move |&&d2| d2 > d1 && d2 % d1 == 0 && trial_is_prime(d2 / d1))
                .map(move |&d2| (d1, d2))
        })
        .collect()
}

pub fn divisor_complex(n: u64) -> DivisorComplex {
    let divisors = divisors_of(n);
    let edges = covering_edges(&divisors, n);
    DivisorComplex {
        n,
        divisors,
        covering_edges: edges,
    }
}

pub fn l1_logarithmic_norm(complex: &DivisorComplex) -> f64 {
    complex
        .covering_edges
        .iter()
        .map(|&(d1, d2)| ((d2 as f64).ln() - (d1 as f64).ln()).abs())
        .sum()
}

fn to_finite_poset(complex: &DivisorComplex) -> FinitePoset {
    let nodes: Vec<String> = complex.divisors.iter().map(|d| d.to_string()).collect();
    let covering: Vec<(String, String)> = complex
        .covering_edges
        .iter()
        .map(|(d1, d2)| (d1.to_string(), d2.to_string()))
        .collect();
    FinitePoset {
        nodes,
        covering_edges: covering,
    }
}

fn logarithmic_section(complex: &DivisorComplex) -> Section {
    let values: HashMap<String, f64> = complex
        .divisors
        .iter()
        .map(|&d| (d.to_string(), (d as f64).ln()))
        .collect();
    Section { values }
}

pub fn l1_norm_via_engine(complex: &DivisorComplex) -> f64 {
    let poset = to_finite_poset(complex);
    let section = logarithmic_section(complex);
    CoboundaryNorm::compute_l1_rigidity(&poset, &section)
}

pub fn regge_betti_functional(complex: &DivisorComplex) -> usize {
    let vertices: Vec<Simplex> = complex
        .divisors
        .iter()
        .enumerate()
        .map(|(i, _)| vec![i])
        .collect();

    let div_to_idx: HashMap<u64, usize> = complex
        .divisors
        .iter()
        .enumerate()
        .map(|(i, &d)| (d, i))
        .collect();

    let edges: Vec<Simplex> = complex
        .covering_edges
        .iter()
        .filter_map(|&(d1, d2)| {
            let i = div_to_idx.get(&d1)?;
            let j = div_to_idx.get(&d2)?;
            Some(vec![*i, *j])
        })
        .collect();

    let d0 = coboundary_matrix(&vertices, &edges);

    let d1 = DMatrix::<f64>::zeros(0, edges.len());

    betti_number(&d1, Some(&d0))
}

pub fn regge_functional_direct(complex: &DivisorComplex) -> usize {
    let e = complex.covering_edges.len();
    let v = complex.divisors.len();
    (e + 1).saturating_sub(v)
}

pub fn primality_verdict(n: u64) -> PrimalityVerdict {
    let complex = divisor_complex(n);
    let l1 = l1_logarithmic_norm(&complex);
    let betti = regge_betti_functional(&complex);
    let r = regge_functional_direct(&complex);

    PrimalityVerdict {
        n,
        betti_1: betti,
        l1_norm: l1,
        num_divisors: complex.divisors.len(),
        num_covering_edges: complex.covering_edges.len(),
        regge_functional: r,
        is_prime: r == 0,
    }
}

fn mod_exp_morphism(base: u64, exp: u64, modulus: u64) -> u64 {
    let bits: Vec<bool> = (0..64)
        .rev()
        .map(|i| (exp >> i) & 1 == 1)
        .skip_while(|&b| !b)
        .collect();

    bits.iter().fold(1u64, |acc, &bit| {
        let squared = (acc * acc) % modulus;
        match bit {
            true => (squared * (base % modulus)) % modulus,
            false => squared,
        }
    })
}

fn modular_trace(base: u64, n: u64) -> Vec<u64> {
    (0..n).map(|x| mod_exp_morphism(base, x, n)).collect()
}

fn detect_period(base: u64, n: u64) -> Option<u64> {
    (1..n).find(|&r| mod_exp_morphism(base, r, n) == 1)
}

fn modular_holonomy(trace: &[u64]) -> f64 {
    trace
        .windows(2)
        .map(|w| (w[1] as f64 - w[0] as f64).abs())
        .sum()
}

pub fn shor_l1_analysis(n: u64, base: u64) -> ShorL1Analysis {
    let trace = modular_trace(base, n);
    let period = detect_period(base, n);
    let holonomy = modular_holonomy(&trace);
    let full_fermat = period.map_or(false, |r| r == n - 1);

    ShorL1Analysis {
        n,
        base,
        period,
        holonomy,
        full_fermat_period: full_fermat,
    }
}

pub fn wilson_l1_defect(n: u64) -> (u64, bool) {
    match n {
        0 | 1 => (0, false),
        _ => {
            let factorial_mod = (1..n).fold(1u64, |acc, k| acc.checked_mul(k).map_or(0, |v| v % n));
            let defect = ((factorial_mod as i64) - ((n - 1) as i64)).unsigned_abs();
            (defect, defect == 0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_divisors_of_prime() {
        assert_eq!(divisors_of(7), vec![1, 7]);
        assert_eq!(divisors_of(13), vec![1, 13]);
        assert_eq!(divisors_of(2), vec![1, 2]);
    }

    #[test]
    fn test_divisors_of_composite() {
        assert_eq!(divisors_of(12), vec![1, 2, 3, 4, 6, 12]);
        assert_eq!(divisors_of(15), vec![1, 3, 5, 15]);
        assert_eq!(divisors_of(6), vec![1, 2, 3, 6]);
    }

    #[test]
    fn test_regge_functional_primes() {
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
            .iter()
            .for_each(|&p| {
                let v = primality_verdict(p);
                assert_eq!(
                    v.regge_functional, 0,
                    "Prime {} should have R(N) = 0, got R = {}",
                    p, v.regge_functional
                );
                assert!(v.is_prime, "Prime {} classified as composite", p);
                assert_eq!(
                    v.num_divisors, 2,
                    "Prime {} should have exactly 2 divisors",
                    p
                );
                assert_eq!(
                    v.num_covering_edges, 1,
                    "Prime {} should have exactly 1 covering edge",
                    p
                );
            });
    }

    #[test]
    fn test_regge_functional_composites() {
        [4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 30]
            .iter()
            .for_each(|&n| {
                let v = primality_verdict(n);
                assert!(
                    v.regge_functional >= 1,
                    "Composite {} should have R(N) ≥ 1, got R = {}",
                    n,
                    v.regge_functional
                );
                assert!(!v.is_prime, "Composite {} classified as prime", n);
            });
    }

    #[test]
    fn test_betti_matches_direct() {
        (2..=50).for_each(|n| {
            let complex = divisor_complex(n);
            let betti = regge_betti_functional(&complex);
            let direct = regge_functional_direct(&complex);
            assert_eq!(
                betti, direct,
                "β₁ mismatch for N={}: SVD={}, direct={}",
                n, betti, direct
            );
        });
    }

    #[test]
    fn test_semiprime_betti_one() {
        [6, 10, 14, 15, 21, 22, 26, 33, 34, 35]
            .iter()
            .for_each(|&n| {
                let v = primality_verdict(n);
                assert_eq!(
                    v.regge_functional, 1,
                    "Semiprime {} should have R(N) = 1, got {}",
                    n, v.regge_functional
                );
            });
    }

    #[test]
    fn test_l1_norm_prime() {
        let v = primality_verdict(7);
        assert!(
            (v.l1_norm - 7.0_f64.ln()).abs() < 1e-10,
            "L1 norm for prime 7 should be ln(7), got {}",
            v.l1_norm
        );
    }

    #[test]
    fn test_l1_norm_composite() {
        let complex = divisor_complex(6);
        let norm = l1_logarithmic_norm(&complex);
        let expected = 2.0 * (2.0_f64.ln()) + 2.0 * (3.0_f64.ln());
        assert!(
            (norm - expected).abs() < 1e-10,
            "L1 norm for 6 should be {}, got {}",
            expected,
            norm
        );
    }

    #[test]
    fn test_l1_engine_consistency() {
        (2..=30).for_each(|n| {
            let complex = divisor_complex(n);
            let direct = l1_logarithmic_norm(&complex);
            let engine = l1_norm_via_engine(&complex);
            assert!(
                (direct - engine).abs() < 1e-10,
                "L1 norm mismatch for N={}: direct={}, engine={}",
                n,
                direct,
                engine
            );
        });
    }

    #[test]
    fn test_shor_prime_full_period() {
        let analysis = shor_l1_analysis(5, 2);
        assert_eq!(analysis.period, Some(4));
        assert!(analysis.full_fermat_period);
    }

    #[test]
    fn test_shor_composite_short_period() {
        let analysis = shor_l1_analysis(15, 2);
        assert!(
            analysis.period.map_or(true, |r| r < 14),
            "Composite 15 should have period < 14"
        );
        assert!(!analysis.full_fermat_period);
    }

    #[test]
    fn test_wilson_primes() {
        [2, 3, 5, 7, 11, 13, 17, 19, 23].iter().for_each(|&p| {
            let (defect, is_prime) = wilson_l1_defect(p);
            assert_eq!(defect, 0, "Wilson defect for prime {} should be 0", p);
            assert!(is_prime, "Wilson test failed for prime {}", p);
        });
    }

    #[test]
    fn test_wilson_composites() {
        [4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20]
            .iter()
            .for_each(|&n| {
                let (defect, is_prime) = wilson_l1_defect(n);
                assert!(
                    defect > 0,
                    "Wilson defect for composite {} should be > 0",
                    n
                );
                assert!(!is_prime, "Wilson test false positive for composite {}", n);
            });
    }

    #[test]
    fn test_mod_exp_morphism() {
        assert_eq!(mod_exp_morphism(2, 10, 1000), 24); // 1024 mod 1000
        assert_eq!(mod_exp_morphism(2, 0, 7), 1); // 2^0 = 1
        assert_eq!(mod_exp_morphism(3, 4, 5), 1); // 81 mod 5 = 1
    }

    #[test]
    fn test_primality_sweep_2_to_100() {
        let known_primes: Vec<u64> = vec![
            2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
            89, 97,
        ];

        (2..=100).for_each(|n| {
            let v = primality_verdict(n);
            let expected = known_primes.contains(&n);
            assert_eq!(
                v.is_prime,
                expected,
                "Primality mismatch for N={}: got is_prime={}, expected {}. \
                 R(N)={}, β₁={}, |Div|={}, |E_cov|={}",
                n,
                v.is_prime,
                expected,
                v.regge_functional,
                v.betti_1,
                v.num_divisors,
                v.num_covering_edges
            );
        });
    }
}
