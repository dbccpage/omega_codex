// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__cyrillic_fisher.rs bytes=12554 sha256=6ca448f9227c15205f9f0712f930c878261a879cba86b832fd81b6b80a856962
//! # L050 — Fisher Information on Cyrillic Unigrams (Test 28)
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Information Geometry
//! substrate: Rust
//!
//! **Problem 28:** Compute the Fisher information metric g_ij over a categorical
//! distribution of Cyrillic unigrams to measure lexical divergence in Russian texts.
//!
//! **Mathematical Background:**
//! For a categorical distribution with probabilities p = (p_1, ..., p_k):
//! - The Fisher information metric is: G_ij = delta_ij / p_i (on the interior of simplex)
//! - The simplex is parametrized by theta = (theta_1, ..., theta_{k-1}), p_k = 1 - sum(theta)
//! - The natural distance is: d(p, q)^2 = sum_i (sqrt(p_i) - sqrt(q_i))^2 (Hellinger)
//!
//! For Russian text analysis:
//! - 33 letters in Russian alphabet (32 + soft sign)
//! - Unigram frequencies vary significantly between texts/genres
//!
//! Tower bridges:
//!   down -> l018 (probability), l022 (Riemannian metrics)
//!   up   -> l097/sbe/metrics (quantum Fisher)

/// The 33 letters of the Russian Cyrillic alphabet.
/// Lowercase versions: a-ya (with hard/soft signs).
pub const CYRILLIC_ALPHABET: &[char] = &[
    '\u{0430}', // a
    '\u{0431}', // b
    '\u{0432}', // v
    '\u{0433}', // g
    '\u{0434}', // d
    '\u{0435}', // e
    '\u{0451}', // yo
    '\u{0436}', // zh
    '\u{0437}', // z
    '\u{0438}', // i
    '\u{0439}', // j (short i)
    '\u{043a}', // k
    '\u{043b}', // l
    '\u{043c}', // m
    '\u{043d}', // n
    '\u{043e}', // o
    '\u{043f}', // p
    '\u{0440}', // r
    '\u{0441}', // s
    '\u{0442}', // t
    '\u{0443}', // u
    '\u{0444}', // f
    '\u{0445}', // kh
    '\u{0446}', // ts
    '\u{0447}', // ch
    '\u{0448}', // sh
    '\u{0449}', // shch
    '\u{044a}', // hard sign
    '\u{044b}', // y
    '\u{044c}', // soft sign
    '\u{044d}', // e (reversed)
    '\u{044e}', // yu
    '\u{044f}', // ya
];

/// Count unigram frequencies in a Russian text.
/// Returns a vector of counts for each letter in CYRILLIC_ALPHABET.
pub fn count_cyrillic_unigrams(text: &str) -> Vec<u64> {
    let mut counts = vec![0u64; CYRILLIC_ALPHABET.len()];

    for c in text.chars() {
        let lower = c.to_lowercase().next().unwrap_or(c);
        if let Some(idx) = CYRILLIC_ALPHABET.iter().position(|&x| x == lower) {
            counts[idx] += 1;
        }
    }

    counts
}

/// Convert counts to probability distribution.
/// Adds smoothing to avoid zero probabilities.
pub fn counts_to_distribution(counts: &[u64], smoothing: f64) -> Vec<f64> {
    let total: f64 = counts.iter().map(|&c| c as f64 + smoothing).sum();
    if total < 1e-15 {
        // Uniform distribution if empty
        let k = counts.len();
        return vec![1.0 / k as f64; k];
    }

    counts
        .iter()
        .map(|&c| (c as f64 + smoothing) / total)
        .collect()
}

/// Fisher information metric for a categorical distribution.
///
/// For categorical with probabilities p = (p_1, ..., p_k):
/// G_ij = delta_ij / p_i (on the full k-dimensional space)
///
/// When parametrized on the (k-1)-simplex with theta_i = p_i for i < k:
/// G_ij = delta_ij / p_i + 1 / p_k (for i,j < k)
///
/// We return the simpler diagonal form G_ii = 1/p_i.
pub fn fisher_categorical(probs: &[f64]) -> Vec<Vec<f64>> {
    let k = probs.len();
    let mut g = vec![vec![0.0; k]; k];

    for i in 0..k {
        let p_i = probs[i].max(1e-15); // Avoid division by zero
        g[i][i] = 1.0 / p_i;
    }

    g
}

/// Fisher information metric on the (k-1)-simplex.
/// Parametrized by theta = (p_1, ..., p_{k-1}), p_k = 1 - sum(theta).
///
/// G_ij = delta_ij / p_i + 1/p_k
pub fn fisher_simplex(probs: &[f64]) -> Vec<Vec<f64>> {
    let k = probs.len();
    if k < 2 {
        return vec![vec![1.0]];
    }

    let p_k = probs[k - 1].max(1e-15);
    let inv_pk = 1.0 / p_k;

    let n = k - 1; // Dimension of simplex
    let mut g = vec![vec![0.0; n]; n];

    for i in 0..n {
        let p_i = probs[i].max(1e-15);
        g[i][i] = 1.0 / p_i + inv_pk;

        for j in (i + 1)..n {
            // Off-diagonal: G_ij = 1/p_k
            g[i][j] = inv_pk;
            g[j][i] = inv_pk;
        }
    }

    g
}

/// Hellinger distance between two probability distributions.
/// d_H(p, q)^2 = (1/2) * sum_i (sqrt(p_i) - sqrt(q_i))^2
///
/// This is the geodesic distance in the Fisher geometry (up to a constant).
pub fn hellinger_distance(p: &[f64], q: &[f64]) -> f64 {
    if p.len() != q.len() {
        return f64::INFINITY;
    }

    let sum: f64 = p
        .iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            let diff = pi.max(0.0).sqrt() - qi.max(0.0).sqrt();
            diff * diff
        })
        .sum();

    (0.5 * sum).sqrt()
}

/// Bhattacharyya distance: -ln(sum_i sqrt(p_i * q_i))
/// Related to Hellinger: d_B = -ln(1 - d_H^2)
pub fn bhattacharyya_distance(p: &[f64], q: &[f64]) -> f64 {
    if p.len() != q.len() {
        return f64::INFINITY;
    }

    let bc: f64 = p
        .iter()
        .zip(q)
        .map(|(&pi, &qi)| (pi.max(0.0) * qi.max(0.0)).sqrt())
        .sum();

    -bc.max(1e-15).ln()
}

/// Compute the lexical divergence between two Russian texts.
/// Returns (hellinger_distance, bhattacharyya_distance, fisher_trace_at_p1).
pub fn lexical_divergence(text1: &str, text2: &str, smoothing: f64) -> (f64, f64, f64) {
    let counts1 = count_cyrillic_unigrams(text1);
    let counts2 = count_cyrillic_unigrams(text2);

    let p1 = counts_to_distribution(&counts1, smoothing);
    let p2 = counts_to_distribution(&counts2, smoothing);

    let hellinger = hellinger_distance(&p1, &p2);
    let bhattacharyya = bhattacharyya_distance(&p1, &p2);

    // Fisher metric trace at p1 (sum of 1/p_i)
    let g1 = fisher_categorical(&p1);
    let fisher_trace: f64 = (0..g1.len()).map(|i| g1[i][i]).sum();

    (hellinger, bhattacharyya, fisher_trace)
}

/// **Main Test 28:** Compute Fisher information metric on Cyrillic unigram distribution.
///
/// Returns the Fisher metric matrix for a given Russian text.
pub fn compute_cyrillic_fisher(text: &str, smoothing: f64) -> Vec<Vec<f64>> {
    let counts = count_cyrillic_unigrams(text);
    let probs = counts_to_distribution(&counts, smoothing);
    fisher_categorical(&probs)
}

/// Expected unigram frequencies for standard Russian (approximate).
/// Based on large corpus analysis.
pub fn standard_russian_frequencies() -> Vec<f64> {
    // Approximate frequencies from corpus data (percentages)
    let freqs: Vec<f64> = vec![
        8.01,  // a
        1.59,  // b
        4.54,  // v
        1.70,  // g
        2.98,  // d
        8.45,  // e
        0.04,  // yo
        0.94,  // zh
        1.65,  // z
        7.35,  // i
        1.21,  // j
        3.49,  // k
        4.40,  // l
        3.21,  // m
        6.70,  // n
        10.97, // o
        2.81,  // p
        4.73,  // r
        5.47,  // s
        6.26,  // t
        2.62,  // u
        0.26,  // f
        0.97,  // kh
        0.48,  // ts
        1.44,  // ch
        0.73,  // sh
        0.36,  // shch
        0.04,  // hard sign
        1.90,  // y
        1.74,  // soft sign
        0.32,  // e (reversed)
        0.64,  // yu
        2.01,  // ya
    ];

    let total: f64 = freqs.iter().sum();
    freqs.iter().map(|&f| f / total).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_28_cyrillic_fisher_metric() {
        // TEST 28: Compute Fisher information metric on Cyrillic unigrams

        // Sample Russian text (first line of "The Master and Margarita")
        let text = "В час жаркого весеннего заката на Патриарших прудах появились два гражданина";

        let fisher = compute_cyrillic_fisher(text, 0.1);

        // Fisher matrix should be 33x33 (one dimension per letter)
        assert_eq!(fisher.len(), 33);
        assert_eq!(fisher[0].len(), 33);

        // Should be diagonal
        for i in 0..33 {
            for j in 0..33 {
                if i != j {
                    assert!(
                        fisher[i][j].abs() < 1e-10,
                        "Fisher should be diagonal, but F[{}][{}] = {}",
                        i,
                        j,
                        fisher[i][j]
                    );
                } else {
                    // Diagonal should be positive (1/p_i > 0)
                    assert!(fisher[i][i] > 0.0);
                }
            }
        }
    }

    #[test]
    fn test_unigram_counting() {
        let text = "абвгд"; // a, b, v, g, d
        let counts = count_cyrillic_unigrams(text);

        // First 5 letters should each have count 1
        for i in 0..5 {
            assert_eq!(counts[i], 1, "Letter {} should have count 1", i);
        }

        // Rest should be 0
        for i in 5..33 {
            assert_eq!(counts[i], 0, "Letter {} should have count 0", i);
        }
    }

    #[test]
    fn test_distribution_normalization() {
        let counts = vec![1, 2, 3, 4];
        let dist = counts_to_distribution(&counts, 0.0);

        let sum: f64 = dist.iter().sum();
        assert!(
            (sum - 1.0).abs() < 1e-10,
            "Distribution should sum to 1, got {}",
            sum
        );
    }

    #[test]
    fn test_hellinger_properties() {
        let p = vec![0.25, 0.25, 0.25, 0.25];
        let q = vec![0.5, 0.5, 0.0, 0.0];

        // Hellinger to self is 0
        assert!((hellinger_distance(&p, &p)).abs() < 1e-10);

        // Hellinger is symmetric
        assert!((hellinger_distance(&p, &q) - hellinger_distance(&q, &p)).abs() < 1e-10);

        // Hellinger is bounded by 1
        assert!(hellinger_distance(&p, &q) <= 1.0 + 1e-10);
    }

    #[test]
    fn test_bhattacharyya_properties() {
        let p = vec![0.25, 0.25, 0.25, 0.25];
        let q = vec![0.25, 0.25, 0.25, 0.25];

        // Distance to self is 0
        assert!((bhattacharyya_distance(&p, &q)).abs() < 1e-10);

        // Different distributions should have positive distance
        let r = vec![0.5, 0.5, 0.0, 0.0];
        assert!(bhattacharyya_distance(&p, &r) > 0.0);
    }

    #[test]
    fn test_lexical_divergence() {
        // Two different Russian texts should have positive divergence
        let text1 = "Мой дядя самых честных правил"; // Pushkin
        let text2 = "В начале было Слово"; // Gospel of John

        let (hell, bhatt, fisher) = lexical_divergence(text1, text2, 0.1);

        // All should be finite and positive
        assert!(hell.is_finite() && hell >= 0.0);
        assert!(bhatt.is_finite() && bhatt >= 0.0);
        assert!(fisher.is_finite() && fisher > 0.0);
    }

    #[test]
    fn test_standard_frequencies() {
        let std_freq = standard_russian_frequencies();

        // Should sum to 1
        let sum: f64 = std_freq.iter().sum();
        assert!(
            (sum - 1.0).abs() < 1e-10,
            "Standard frequencies should sum to 1, got {}",
            sum
        );

        // 'o' should be the most frequent (index 15)
        let max_idx = std_freq
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
            .map(|(i, _)| i)
            .unwrap();
        assert_eq!(max_idx, 15, "'o' should be the most frequent letter");
    }

    #[test]
    fn test_fisher_simplex() {
        let probs = vec![0.25, 0.25, 0.25, 0.25];
        let g = fisher_simplex(&probs);

        // Should be 3x3 for 4-category simplex
        assert_eq!(g.len(), 3);
        assert_eq!(g[0].len(), 3);

        // Should be symmetric
        for i in 0..3 {
            for j in 0..3 {
                assert!(
                    (g[i][j] - g[j][i]).abs() < 1e-10,
                    "Fisher should be symmetric"
                );
            }
        }

        // Should be positive definite (all eigenvalues > 0)
        // For uniform distribution: G_ii = 1/p_i + 1/p_k = 4 + 4 = 8
        // G_ij = 1/p_k = 4 for i != j
        assert!((g[0][0] - 8.0).abs() < 1e-10);
        assert!((g[0][1] - 4.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__cyrillic_fisher.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cyrillic_fisher.rs bytes=8673 sha256=9e60cdc8abc78729bf003d6756a2e27cc6df66a62062205915b32932381a2e8c

pub const CYRILLIC_ALPHABET: &[char] = &[
    '\u{0430}', // a
    '\u{0431}', // b
    '\u{0432}', // v
    '\u{0433}', // g
    '\u{0434}', // d
    '\u{0435}', // e
    '\u{0451}', // yo
    '\u{0436}', // zh
    '\u{0437}', // z
    '\u{0438}', // i
    '\u{0439}', // j (short i)
    '\u{043a}', // k
    '\u{043b}', // l
    '\u{043c}', // m
    '\u{043d}', // n
    '\u{043e}', // o
    '\u{043f}', // p
    '\u{0440}', // r
    '\u{0441}', // s
    '\u{0442}', // t
    '\u{0443}', // u
    '\u{0444}', // f
    '\u{0445}', // kh
    '\u{0446}', // ts
    '\u{0447}', // ch
    '\u{0448}', // sh
    '\u{0449}', // shch
    '\u{044a}', // hard sign
    '\u{044b}', // y
    '\u{044c}', // soft sign
    '\u{044d}', // e (reversed)
    '\u{044e}', // yu
    '\u{044f}', // ya
];

pub fn count_cyrillic_unigrams(text: &str) -> Vec<u64> {
    let mut counts = vec![0u64; CYRILLIC_ALPHABET.len()];

    for c in text.chars() {
        let lower = c.to_lowercase().next().unwrap_or(c);
        if let Some(idx) = CYRILLIC_ALPHABET.iter().position(|&x| x == lower) {
            counts[idx] += 1;
        }
    }

    counts
}

pub fn counts_to_distribution(counts: &[u64], smoothing: f64) -> Vec<f64> {
    let total: f64 = counts.iter().map(|&c| c as f64 + smoothing).sum();
    if total < 1e-15 {
        let k = counts.len();
        return vec![1.0 / k as f64; k];
    }

    counts
        .iter()
        .map(|&c| (c as f64 + smoothing) / total)
        .collect()
}

pub fn fisher_categorical(probs: &[f64]) -> Vec<Vec<f64>> {
    let k = probs.len();
    let mut g = vec![vec![0.0; k]; k];

    for i in 0..k {
        let p_i = probs[i].max(1e-15); // Avoid division by zero
        g[i][i] = 1.0 / p_i;
    }

    g
}

pub fn fisher_simplex(probs: &[f64]) -> Vec<Vec<f64>> {
    let k = probs.len();
    if k < 2 {
        return vec![vec![1.0]];
    }

    let p_k = probs[k - 1].max(1e-15);
    let inv_pk = 1.0 / p_k;

    let n = k - 1; // Dimension of simplex
    let mut g = vec![vec![0.0; n]; n];

    for i in 0..n {
        let p_i = probs[i].max(1e-15);
        g[i][i] = 1.0 / p_i + inv_pk;

        for j in (i + 1)..n {
            g[i][j] = inv_pk;
            g[j][i] = inv_pk;
        }
    }

    g
}

pub fn hellinger_distance(p: &[f64], q: &[f64]) -> f64 {
    if p.len() != q.len() {
        return f64::INFINITY;
    }

    let sum: f64 = p
        .iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            let diff = pi.max(0.0).sqrt() - qi.max(0.0).sqrt();
            diff * diff
        })
        .sum();

    (0.5 * sum).sqrt()
}

pub fn bhattacharyya_distance(p: &[f64], q: &[f64]) -> f64 {
    if p.len() != q.len() {
        return f64::INFINITY;
    }

    let bc: f64 = p
        .iter()
        .zip(q)
        .map(|(&pi, &qi)| (pi.max(0.0) * qi.max(0.0)).sqrt())
        .sum();

    -bc.max(1e-15).ln()
}

pub fn lexical_divergence(text1: &str, text2: &str, smoothing: f64) -> (f64, f64, f64) {
    let counts1 = count_cyrillic_unigrams(text1);
    let counts2 = count_cyrillic_unigrams(text2);

    let p1 = counts_to_distribution(&counts1, smoothing);
    let p2 = counts_to_distribution(&counts2, smoothing);

    let hellinger = hellinger_distance(&p1, &p2);
    let bhattacharyya = bhattacharyya_distance(&p1, &p2);

    let g1 = fisher_categorical(&p1);
    let fisher_trace: f64 = (0..g1.len()).map(|i| g1[i][i]).sum();

    (hellinger, bhattacharyya, fisher_trace)
}

pub fn compute_cyrillic_fisher(text: &str, smoothing: f64) -> Vec<Vec<f64>> {
    let counts = count_cyrillic_unigrams(text);
    let probs = counts_to_distribution(&counts, smoothing);
    fisher_categorical(&probs)
}

pub fn standard_russian_frequencies() -> Vec<f64> {
    let freqs: Vec<f64> = vec![
        8.01,  // a
        1.59,  // b
        4.54,  // v
        1.70,  // g
        2.98,  // d
        8.45,  // e
        0.04,  // yo
        0.94,  // zh
        1.65,  // z
        7.35,  // i
        1.21,  // j
        3.49,  // k
        4.40,  // l
        3.21,  // m
        6.70,  // n
        10.97, // o
        2.81,  // p
        4.73,  // r
        5.47,  // s
        6.26,  // t
        2.62,  // u
        0.26,  // f
        0.97,  // kh
        0.48,  // ts
        1.44,  // ch
        0.73,  // sh
        0.36,  // shch
        0.04,  // hard sign
        1.90,  // y
        1.74,  // soft sign
        0.32,  // e (reversed)
        0.64,  // yu
        2.01,  // ya
    ];

    let total: f64 = freqs.iter().sum();
    freqs.iter().map(|&f| f / total).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_28_cyrillic_fisher_metric() {

        let text = "В час жаркого весеннего заката на Патриарших прудах появились два гражданина";

        let fisher = compute_cyrillic_fisher(text, 0.1);

        assert_eq!(fisher.len(), 33);
        assert_eq!(fisher[0].len(), 33);

        for i in 0..33 {
            for j in 0..33 {
                if i != j {
                    assert!(
                        fisher[i][j].abs() < 1e-10,
                        "Fisher should be diagonal, but F[{}][{}] = {}",
                        i,
                        j,
                        fisher[i][j]
                    );
                } else {
                    assert!(fisher[i][i] > 0.0);
                }
            }
        }
    }

    #[test]
    fn test_unigram_counting() {
        let text = "абвгд"; // a, b, v, g, d
        let counts = count_cyrillic_unigrams(text);

        for i in 0..5 {
            assert_eq!(counts[i], 1, "Letter {} should have count 1", i);
        }

        for i in 5..33 {
            assert_eq!(counts[i], 0, "Letter {} should have count 0", i);
        }
    }

    #[test]
    fn test_distribution_normalization() {
        let counts = vec![1, 2, 3, 4];
        let dist = counts_to_distribution(&counts, 0.0);

        let sum: f64 = dist.iter().sum();
        assert!(
            (sum - 1.0).abs() < 1e-10,
            "Distribution should sum to 1, got {}",
            sum
        );
    }

    #[test]
    fn test_hellinger_properties() {
        let p = vec![0.25, 0.25, 0.25, 0.25];
        let q = vec![0.5, 0.5, 0.0, 0.0];

        assert!((hellinger_distance(&p, &p)).abs() < 1e-10);

        assert!((hellinger_distance(&p, &q) - hellinger_distance(&q, &p)).abs() < 1e-10);

        assert!(hellinger_distance(&p, &q) <= 1.0 + 1e-10);
    }

    #[test]
    fn test_bhattacharyya_properties() {
        let p = vec![0.25, 0.25, 0.25, 0.25];
        let q = vec![0.25, 0.25, 0.25, 0.25];

        assert!((bhattacharyya_distance(&p, &q)).abs() < 1e-10);

        let r = vec![0.5, 0.5, 0.0, 0.0];
        assert!(bhattacharyya_distance(&p, &r) > 0.0);
    }

    #[test]
    fn test_lexical_divergence() {
        let text1 = "Мой дядя самых честных правил"; // Pushkin
        let text2 = "В начале было Слово"; // Gospel of John

        let (hell, bhatt, fisher) = lexical_divergence(text1, text2, 0.1);

        assert!(hell.is_finite() && hell >= 0.0);
        assert!(bhatt.is_finite() && bhatt >= 0.0);
        assert!(fisher.is_finite() && fisher > 0.0);
    }

    #[test]
    fn test_standard_frequencies() {
        let std_freq = standard_russian_frequencies();

        let sum: f64 = std_freq.iter().sum();
        assert!(
            (sum - 1.0).abs() < 1e-10,
            "Standard frequencies should sum to 1, got {}",
            sum
        );

        let max_idx = std_freq
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
            .map(|(i, _)| i)
            .unwrap();
        assert_eq!(max_idx, 15, "'o' should be the most frequent letter");
    }

    #[test]
    fn test_fisher_simplex() {
        let probs = vec![0.25, 0.25, 0.25, 0.25];
        let g = fisher_simplex(&probs);

        assert_eq!(g.len(), 3);
        assert_eq!(g[0].len(), 3);

        for i in 0..3 {
            for j in 0..3 {
                assert!(
                    (g[i][j] - g[j][i]).abs() < 1e-10,
                    "Fisher should be symmetric"
                );
            }
        }

        assert!((g[0][0] - 8.0).abs() < 1e-10);
        assert!((g[0][1] - 4.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cyrillic_fisher.rs
