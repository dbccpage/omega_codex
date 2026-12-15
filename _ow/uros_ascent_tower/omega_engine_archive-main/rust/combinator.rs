// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l039__combinator.rs bytes=3137 sha256=5dd5190bd47814eb7f38fd6f8dc7331be44d7076151391cdf3cf20b0e691317d
//! --- yaml
//! title: combinator
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Combinatorics
//! substrate: Rust
//! ---
//! # L039 — Combinatorics
//!
//! Counting, permutations, partitions, generating functions.
//! The bridge between finite structures and analytic methods.
//!
//! Tower bridges:
//!   down → l006 (binomial coefficients), l010 (generating function = power series)
//!   up   → l097/meron_cluster (cluster counting), l040 (representation theory = symmetric group)

/// Factorial n! (u64, exact for n ≤ 20).
pub fn factorial(n: u64) -> u64 {
    (1..=n).product()
}

/// Binomial coefficient C(n,k) via multiplicative formula.
pub fn binom(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k); // symmetry
    (0..k).fold(1u64, |acc, i| acc * (n - i) / (i + 1))
}

/// Stirling numbers of the second kind S(n,k): ways to partition n labeled items into k unlabeled non-empty subsets.
pub fn stirling2(n: u64, k: u64) -> u64 {
    if n == 0 && k == 0 {
        return 1;
    }
    if n == 0 || k == 0 {
        return 0;
    }
    if k > n {
        return 0;
    }
    // Recurrence: S(n,k) = k·S(n-1,k) + S(n-1,k-1)
    let mut dp = vec![vec![0u64; (k + 1) as usize]; (n + 1) as usize];
    dp[0][0] = 1;
    for i in 1..=(n as usize) {
        for j in 1..=(k as usize).min(i) {
            dp[i][j] = (j as u64) * dp[i - 1][j] + dp[i - 1][j - 1];
        }
    }
    dp[n as usize][k as usize]
}

/// Integer partitions p(n): number of ways to write n as sum of positive integers.
pub fn partition_count(n: usize) -> u64 {
    let mut dp = vec![0u64; n + 1];
    dp[0] = 1;
    for k in 1..=n {
        for i in k..=n {
            dp[i] += dp[i - k];
        }
    }
    dp[n]
}

/// Catalan numbers Cₙ = C(2n,n)/(n+1): counts Dyck paths, triangulations, etc.
pub fn catalan(n: u64) -> u64 {
    binom(2 * n, n) / (n + 1)
}

/// Generating function evaluation: Σ aᵢ xⁱ at x.
pub fn generating_fn(coeffs: &[f64], x: f64) -> f64 {
    coeffs
        .iter()
        .enumerate()
        .map(|(i, &a)| a * x.powi(i as i32))
        .sum()
}

/// Inclusion-exclusion: |A₁ ∪ ... ∪ Aₙ| = Σ|Aᵢ| - Σ|Aᵢ∩Aⱼ| + ...
/// `intersections[k]` = sum of sizes of all k-fold intersections.
pub fn inclusion_exclusion(intersections: &[i64]) -> i64 {
    intersections
        .iter()
        .enumerate()
        .map(|(k, &s)| if k % 2 == 0 { s } else { -s })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_binom_8_choose_2() {
        assert_eq!(binom(8, 2), 28); // THE SBE dimension
    }

    #[test]
    fn test_catalan() {
        // C₀=1, C₁=1, C₂=2, C₃=5, C₄=14
        assert_eq!(catalan(4), 14);
    }

    #[test]
    fn test_partition_5() {
        // p(5) = 7: 5, 4+1, 3+2, 3+1+1, 2+2+1, 2+1+1+1, 1+1+1+1+1
        assert_eq!(partition_count(5), 7);
    }

    #[test]
    fn test_stirling2() {
        // S(4,2) = 7
        assert_eq!(stirling2(4, 2), 7);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l039__combinator.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__combinator.rs bytes=1813 sha256=e83c331583f467e3c9818c60a0346cb17637575dae0d78be51377a646180db1e

pub fn factorial(n: u64) -> u64 {
    (1..=n).product()
}

pub fn binom(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k); // symmetry
    (0..k).fold(1u64, |acc, i| acc * (n - i) / (i + 1))
}

pub fn stirling2(n: u64, k: u64) -> u64 {
    if n == 0 && k == 0 {
        return 1;
    }
    if n == 0 || k == 0 {
        return 0;
    }
    if k > n {
        return 0;
    }
    let mut dp = vec![vec![0u64; (k + 1) as usize]; (n + 1) as usize];
    dp[0][0] = 1;
    for i in 1..=(n as usize) {
        for j in 1..=(k as usize).min(i) {
            dp[i][j] = (j as u64) * dp[i - 1][j] + dp[i - 1][j - 1];
        }
    }
    dp[n as usize][k as usize]
}

pub fn partition_count(n: usize) -> u64 {
    let mut dp = vec![0u64; n + 1];
    dp[0] = 1;
    for k in 1..=n {
        for i in k..=n {
            dp[i] += dp[i - k];
        }
    }
    dp[n]
}

pub fn catalan(n: u64) -> u64 {
    binom(2 * n, n) / (n + 1)
}

pub fn generating_fn(coeffs: &[f64], x: f64) -> f64 {
    coeffs
        .iter()
        .enumerate()
        .map(|(i, &a)| a * x.powi(i as i32))
        .sum()
}

pub fn inclusion_exclusion(intersections: &[i64]) -> i64 {
    intersections
        .iter()
        .enumerate()
        .map(|(k, &s)| if k % 2 == 0 { s } else { -s })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_binom_8_choose_2() {
        assert_eq!(binom(8, 2), 28); // THE SBE dimension
    }

    #[test]
    fn test_catalan() {
        assert_eq!(catalan(4), 14);
    }

    #[test]
    fn test_partition_5() {
        assert_eq!(partition_count(5), 7);
    }

    #[test]
    fn test_stirling2() {
        assert_eq!(stirling2(4, 2), 7);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__combinator.rs
