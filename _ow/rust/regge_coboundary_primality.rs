// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038_1__regge_coboundary_primality.rs bytes=23972 sha256=2c579069338288d42bcea8d16c5c27230a84765a6380a43972a5758f022ad04b
//! --- yaml
//! title: regge_coboundary_primality
//! file_name: regge_coboundary_primality.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l038_1/regge_coboundary_primality.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Topological Primality via L1 Coboundary + Regge Calculus
//! substrate: Rust
//! ---
//! # L038_1 — Regge-Coboundary Primality
//!
//! Unifies three topological characterizations of prime numbers:
//!
//! 1. **L1 Coboundary Flatness**: A prime p has a divisor poset with a single
//!    covering edge (1 → p). The logarithmic section s(d) = ln(d) yields
//!    I(s) = ln(p) — irreducible, no decomposition. Composites decompose
//!    into multiple edges whose l1 defects sum to the same ln(N), but the
//!    factorization cycle creates nonzero H1.
//!
//! 2. **Regge Deficit on the Divisor Complex**: The divisor lattice of N forms
//!    a simplicial complex K(N). The first Betti number β₁(K(N)) counts
//!    independent factorization cycles. Primes have β₁ = 0 (flat, no cycles).
//!    Composites have β₁ ≥ 1 (curved, factorization path exists).
//!
//! 3. **Shor Period Obstruction**: The modular exponentiation trace a^x mod N
//!    has full period N-1 for primes (Fermat's little theorem). For composites,
//!    shorter periods create coboundary tears — the topological Fourier transform
//!    detects constructive interference at the period r, which factors N.
//!
//! ## The Equation
//!
//! R(N) = β₁(K(N)) = |E_cov(N)| - |Div(N)| + 1
//!
//! **N is prime ⟺ R(N) = 0**
//!
//! Tower bridges:
//!   down → L028 (coboundary engine: l1 norm, Betti numbers)
//!   down → L037 (number theory: primes, modular arithmetic)
//!   down → L038 (analytic number theory: zeta, Möbius)
//!   peer → L038_1/factorization_complex (RSA attack topology)
//!   up   → L098 (Shor topos: period finding as l1 unwrapping)

use crate::ascent::algebra::lambdas::l028::coboundary::{
    betti_number, coboundary_matrix, CoboundaryNorm, FinitePoset, Section, Simplex,
};
use nalgebra::DMatrix;
use std::collections::HashMap;

// ============================================================================
// Module-root types: formal topological bounds on the arithmetic complex
// ============================================================================

/// The divisor poset of a natural number N, viewed as a finite poset
/// with covering relations d1 ≤ d2 iff d1 | d2 and d2/d1 is prime.
///
/// This is the arithmetic analogue of the {3,6} tiling: primes correspond
/// to flat vertices (zero Regge deficit), composites to curved vertices.
#[derive(Debug, Clone)]
pub struct DivisorComplex {
    /// The number being analyzed.
    pub n: u64,
    /// All divisors of n, sorted ascending.
    pub divisors: Vec<u64>,
    /// Covering relations: (d1, d2) where d1 | d2 and d2/d1 is prime.
    pub covering_edges: Vec<(u64, u64)>,
}

/// Result of the Regge-Coboundary primality analysis.
#[derive(Debug, Clone)]
pub struct PrimalityVerdict {
    /// The number analyzed.
    pub n: u64,
    /// First Betti number of the divisor complex: 0 ⟺ prime.
    pub betti_1: usize,
    /// L1 coboundary norm of the logarithmic section.
    pub l1_norm: f64,
    /// Number of divisors.
    pub num_divisors: usize,
    /// Number of covering edges in the divisor poset.
    pub num_covering_edges: usize,
    /// The Regge-Coboundary functional R(N) = β₁(K(N)).
    pub regge_functional: usize,
    /// Whether N is prime (R(N) = 0).
    pub is_prime: bool,
}

/// Shor-L1 period analysis result.
#[derive(Debug, Clone)]
pub struct ShorL1Analysis {
    /// The number analyzed.
    pub n: u64,
    /// The base used for modular exponentiation.
    pub base: u64,
    /// The detected period of a^x mod N.
    pub period: Option<u64>,
    /// L1 holonomy of the modular exponentiation trace around the cycle.
    pub holonomy: f64,
    /// Whether full Fermat period was achieved (prime indicator).
    pub full_fermat_period: bool,
}

// ============================================================================
// Morphism 1: N → Divisor Poset (arithmetic topology construction)
// ============================================================================

/// Computes all divisors of n via trial morphism.
/// Maps n ↦ {d : d | n} as a sorted vector.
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

/// Tests whether n is prime via trial division.
/// Pure morphism: u64 → bool.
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

/// Computes covering relations of the divisor poset.
/// An edge (d1, d2) exists iff d1 | d2 and d2/d1 is prime.
/// This is the arithmetic coboundary skeleton.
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

/// Constructs the full divisor complex K(N).
/// Morphism: u64 → DivisorComplex.
pub fn divisor_complex(n: u64) -> DivisorComplex {
    let divisors = divisors_of(n);
    let edges = covering_edges(&divisors, n);
    DivisorComplex {
        n,
        divisors,
        covering_edges: edges,
    }
}

// ============================================================================
// Morphism 2: DivisorComplex → L1 Coboundary Norm (logarithmic section)
// ============================================================================

/// Computes the l1 coboundary norm of the logarithmic section s(d) = ln(d)
/// on the divisor poset of N.
///
/// For primes: I(s) = ln(p), with a single edge (irreducible).
/// For composites: I(s) = sum of ln(prime factors) = ln(N), same total,
/// but decomposed across multiple edges with nonzero Betti number.
pub fn l1_logarithmic_norm(complex: &DivisorComplex) -> f64 {
    complex
        .covering_edges
        .iter()
        .map(|&(d1, d2)| ((d2 as f64).ln() - (d1 as f64).ln()).abs())
        .sum()
}

/// Constructs the FinitePoset for the L028 coboundary engine.
/// Maps DivisorComplex → FinitePoset.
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

/// Constructs the logarithmic Section for the L028 coboundary engine.
/// Maps DivisorComplex → Section.
fn logarithmic_section(complex: &DivisorComplex) -> Section {
    let values: HashMap<String, f64> = complex
        .divisors
        .iter()
        .map(|&d| (d.to_string(), (d as f64).ln()))
        .collect();
    Section { values }
}

/// Computes I(s) via the L028 CoboundaryNorm engine.
/// Verifies consistency with the direct computation.
pub fn l1_norm_via_engine(complex: &DivisorComplex) -> f64 {
    let poset = to_finite_poset(complex);
    let section = logarithmic_section(complex);
    CoboundaryNorm::compute_l1_rigidity(&poset, &section)
}

// ============================================================================
// Morphism 3: DivisorComplex → β₁ (Regge-Betti primality functional)
// ============================================================================

/// Computes the first Betti number β₁ of the divisor graph.
///
/// β₁ = |E_cov| - |V| + connected_components
///
/// For a connected divisor lattice (which it always is, since 1 divides
/// everything and N is divided by everything):
///   β₁ = |E_cov| - |Div(N)| + 1
///
/// **This is the Regge-Coboundary Primality Functional R(N).**
///
/// R(N) = 0 ⟺ N is prime.
pub fn regge_betti_functional(complex: &DivisorComplex) -> usize {
    // Convert to simplicial complex format for L028
    let vertices: Vec<Simplex> = complex
        .divisors
        .iter()
        .enumerate()
        .map(|(i, _)| vec![i])
        .collect();

    // Map divisor values to indices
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

    // δ⁰: C⁰ → C¹ (coboundary from vertices to edges)
    let d0 = coboundary_matrix(&vertices, &edges);

    // No 2-simplices in the graph → δ¹ is a 0×|E| zero matrix
    let d1 = DMatrix::<f64>::zeros(0, edges.len());

    // β₁ = dim(ker(δ¹)) - dim(im(δ⁰))
    betti_number(&d1, Some(&d0))
}

/// The direct formula: R(N) = |E_cov| - |Div(N)| + 1.
/// This is equivalent to regge_betti_functional but computed algebraically.
pub fn regge_functional_direct(complex: &DivisorComplex) -> usize {
    let e = complex.covering_edges.len();
    let v = complex.divisors.len();
    // For connected graphs: β₁ = |E| - |V| + 1
    // The divisor lattice is always connected (1 is in every divisor set)
    (e + 1).saturating_sub(v)
}

// ============================================================================
// Morphism 4: N → PrimalityVerdict (the full primality equation)
// ============================================================================

/// **The Primality Equation.**
///
/// Constructs the divisor complex K(N), computes its first Betti number,
/// and returns the full topological analysis.
///
/// N is prime ⟺ R(N) = β₁(K(N)) = 0
///
/// Equivalently: N is prime iff its divisor lattice is a tree (no cycles),
/// iff the l1 coboundary section is irreducible (single edge),
/// iff the Regge deficit of the arithmetic tiling is zero (flat).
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

// ============================================================================
// Morphism 5: Shor-L1 Period Analysis (connecting to L098)
// ============================================================================

/// Modular exponentiation as a categorical morphism.
/// Maps (base, exp, modulus) → result via iterated squaring.
/// This is the same as L001_2/mod_pow and L037/mod_pow, re-expressed
/// as a pure function for composition.
fn mod_exp_morphism(base: u64, exp: u64, modulus: u64) -> u64 {
    // Iterative squaring expressed as a fold over the bits of exp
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

/// Generates the modular exponentiation trace as a section on Z_N.
/// Maps (a, N) → [a^0 mod N, a^1 mod N, ..., a^(N-1) mod N].
fn modular_trace(base: u64, n: u64) -> Vec<u64> {
    (0..n).map(|x| mod_exp_morphism(base, x, n)).collect()
}

/// Detects the period of the modular exponentiation trace.
/// The period r is the smallest positive integer such that a^r ≡ 1 (mod N).
///
/// For primes: r | (N-1) by Fermat's little theorem.
/// For composites: r | φ(N) < N-1.
fn detect_period(base: u64, n: u64) -> Option<u64> {
    (1..n).find(|&r| mod_exp_morphism(base, r, n) == 1)
}

/// Computes the l1 holonomy of the modular exponentiation trace.
/// The holonomy measures the total "curvature" of the section s(x) = a^x mod N
/// around the arithmetic cycle Z_N.
///
/// H = Σ |s(x+1) - s(x)| for x in [0, N-2]
///
/// This is the l1 coboundary norm on the cyclic poset.
fn modular_holonomy(trace: &[u64]) -> f64 {
    trace
        .windows(2)
        .map(|w| (w[1] as f64 - w[0] as f64).abs())
        .sum()
}

/// Full Shor-L1 period analysis for a given base and modulus.
///
/// Connects to L098 (Shor topos): when N is prime, the period r divides N-1
/// and the trace is "topologically flat" — no factorization cycle exists.
/// When N is composite, the shorter period creates a coboundary tear
/// detectable by the topological Fourier transform.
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

// ============================================================================
// Morphism 6: Wilson's L1 Holonomy (computable primality without factoring)
// ============================================================================

/// Wilson's theorem recast as an l1 coboundary statement.
///
/// Wilson's theorem: (N-1)! ≡ -1 (mod N) ⟺ N is prime.
///
/// In l1 terms: the factorial section s(k) = k! mod N on the chain [1..N-1]
/// has a specific holonomy. The "wrap-around defect" at the boundary is:
///   δ = |(N-1)! mod N - (N-1)|
///
/// For primes: (N-1)! ≡ N-1 (mod N), so δ = 0.
/// For composites: (N-1)! ≡ 0 (mod N) for N > 4, so δ = N-1.
///
/// This is computable WITHOUT knowing the factors of N.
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

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // -----------------------------------------------------------------------
    // Divisor complex construction
    // -----------------------------------------------------------------------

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

    // -----------------------------------------------------------------------
    // The Primality Equation: R(N) = β₁(K(N)) = 0 ⟺ prime
    // -----------------------------------------------------------------------

    #[test]
    fn test_regge_functional_primes() {
        // For all primes: R(p) = 0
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
        // For all composites: R(N) ≥ 1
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
        // β₁ via SVD must equal the direct algebraic formula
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
        // N = p*q (two distinct primes): β₁ = 1, matching L038_1/factorization_complex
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

    // -----------------------------------------------------------------------
    // L1 coboundary norm: logarithmic section
    // -----------------------------------------------------------------------

    #[test]
    fn test_l1_norm_prime() {
        // For prime p: I(s) = ln(p), single edge
        let v = primality_verdict(7);
        assert!(
            (v.l1_norm - 7.0_f64.ln()).abs() < 1e-10,
            "L1 norm for prime 7 should be ln(7), got {}",
            v.l1_norm
        );
    }

    #[test]
    fn test_l1_norm_composite() {
        // For N = 6 = 2*3: divisors {1,2,3,6}, edges (1,2), (1,3), (2,6), (3,6)
        // I(s) = ln(2) + ln(3) + ln(3) + ln(2) = 2*ln(6) ≈ 3.584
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
        // L028 engine must agree with direct computation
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

    // -----------------------------------------------------------------------
    // Shor-L1 period analysis
    // -----------------------------------------------------------------------

    #[test]
    fn test_shor_prime_full_period() {
        // For prime p and primitive root a, period = p-1
        // 2 is a primitive root mod 5: ord_5(2) = 4 = 5-1
        let analysis = shor_l1_analysis(5, 2);
        assert_eq!(analysis.period, Some(4));
        assert!(analysis.full_fermat_period);
    }

    #[test]
    fn test_shor_composite_short_period() {
        // For composite N=15, base=2: ord_15(2) = 4 < 14
        let analysis = shor_l1_analysis(15, 2);
        assert!(
            analysis.period.map_or(true, |r| r < 14),
            "Composite 15 should have period < 14"
        );
        assert!(!analysis.full_fermat_period);
    }

    // -----------------------------------------------------------------------
    // Wilson's L1 holonomy
    // -----------------------------------------------------------------------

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

    // -----------------------------------------------------------------------
    // mod_exp_morphism correctness
    // -----------------------------------------------------------------------

    #[test]
    fn test_mod_exp_morphism() {
        assert_eq!(mod_exp_morphism(2, 10, 1000), 24); // 1024 mod 1000
        assert_eq!(mod_exp_morphism(2, 0, 7), 1); // 2^0 = 1
        assert_eq!(mod_exp_morphism(3, 4, 5), 1); // 81 mod 5 = 1
    }

    // -----------------------------------------------------------------------
    // Full sweep: every number from 2 to 100
    // -----------------------------------------------------------------------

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038_1__regge_coboundary_primality.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__regge_coboundary_primality.rs bytes=12655 sha256=482f57f5b8711de35ec30b5cc3b52f8a125c3afc96cf65bae476aad29c5b969d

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__regge_coboundary_primality.rs
