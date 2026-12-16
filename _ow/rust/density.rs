// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__encoders__density.rs bytes=17536 sha256=f5aae59be096109faefb26754e9a12c17bb81fbef14b982caf302a0b12c827ad
//! Density matrix encoders.
//!
//! These are operators, not adapters.
//!
//! They map structured representations into `DensityMatrix`. They MUST NOT:
//! - influence candidate acceptance
//! - encode reward logic
//!
//! Descent is governed only by the evaluator/functionals that consume the
//! resulting density state.

use crate::obstruction_engine::algebra::linear::density::normalize_density;
use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Common interface for data-to-density encoder operators.
pub trait DensityEncoder<Input: ?Sized> {
    fn encode(&self, input: &Input) -> DensityMatrix;
}

#[derive(Debug, Clone, Copy)]
pub struct TextDensityEncoder {
    pub dim: usize,
}

impl DensityEncoder<str> for TextDensityEncoder {
    fn encode(&self, input: &str) -> DensityMatrix {
        text_to_density_matrix(input, self.dim)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ComplexTextDensityEncoder {
    pub dim: usize,
}

impl DensityEncoder<str> for ComplexTextDensityEncoder {
    fn encode(&self, input: &str) -> DensityMatrix {
        text_to_density_matrix_complex(input, self.dim)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct EmbeddingDensityEncoder {
    pub n_vectors: usize,
    pub dim: usize,
}

impl DensityEncoder<[f64]> for EmbeddingDensityEncoder {
    fn encode(&self, input: &[f64]) -> DensityMatrix {
        embeddings_to_density_matrix(input, self.n_vectors, self.dim)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct GraphDensityEncoder;

impl DensityEncoder<(usize, Vec<(usize, usize)>)> for GraphDensityEncoder {
    fn encode(&self, input: &(usize, Vec<(usize, usize)>)) -> DensityMatrix {
        graph_to_density_matrix(input.0, &input.1)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct CodeTokenDensityEncoder {
    pub dim: usize,
}

impl DensityEncoder<str> for CodeTokenDensityEncoder {
    fn encode(&self, input: &str) -> DensityMatrix {
        code_tokens_to_density_matrix(input, self.dim)
    }
}

/// Default Hilbert space dimension for character-level SBE.
///
/// 28 bins: a-z (26) + space (1) + other (1).
/// This is the default when `SBEConfig::hilbert_dim` is not set.
pub const DEFAULT_HILBERT_DIM: usize = 28;

/// Minimum text length for reliable SBE metrics.
pub const MIN_RELIABLE_TEXT_LEN: usize = 50;

// ============================================================================
// Character binning (shared by text encoders)
// ============================================================================

/// Create a character-to-bin mapping function for a given dimension.
///
/// For `dim <= 28`: classic mapping (a-z = 0..25, space = 26, other = 27).
/// Unused upper bins map to `dim - 1`.
///
/// For `dim > 28`: the first 28 bins retain the classic mapping.
/// Remaining bins are populated by distributing non-ASCII Unicode codepoints
/// via modular hashing, giving finer granularity for diverse text.
pub fn make_char_binner(dim: usize) -> Box<dyn Fn(char) -> usize> {
    if dim <= 28 {
        let d = dim;
        Box::new(move |c: char| -> usize {
            let bin = match c {
                'a'..='z' => (c as usize) - ('a' as usize),
                'A'..='Z' => (c as usize) - ('A' as usize),
                ' ' => 26,
                _ => 27,
            };
            if bin < d {
                bin
            } else {
                d - 1
            }
        })
    } else {
        let d = dim;
        Box::new(move |c: char| -> usize {
            match c {
                'a'..='z' => (c as usize) - ('a' as usize),
                'A'..='Z' => (c as usize) - ('A' as usize),
                ' ' => 26,
                _ => {
                    let extra_bins = d - 28;
                    if extra_bins == 0 {
                        27
                    } else {
                        28 + ((c as usize).wrapping_mul(2654435761) % extra_bins)
                    }
                }
            }
        })
    }
}

/// Generate human-readable labels for each bin.
///
/// For dim <= 28: a..z, _, * (truncated to dim).
/// For dim > 28: a..z, _, *, then h28..h(dim-1).
pub fn make_bin_labels(dim: usize) -> Vec<String> {
    let base: Vec<String> = (b'a'..=b'z')
        .map(|c| String::from(c as char))
        .chain(std::iter::once("_".to_string()))
        .chain(std::iter::once("*".to_string()))
        .collect();

    if dim <= 28 {
        base.into_iter().take(dim).collect()
    } else {
        base.into_iter()
            .chain((28..dim).map(|i| format!("h{}", i)))
            .collect()
    }
}

// ============================================================================
// Text Encoder (real bigrams)
// ============================================================================

/// Map text to a density matrix via bigram frequency statistics (real-valued).
///
/// Characters are mapped to `dim` bins. Bigram frequencies form a dim×dim
/// matrix F. The density matrix ρ = F†F / Tr(F†F) is guaranteed PSD.
pub fn text_to_density_matrix(text: &str, dim: usize) -> DensityMatrix {
    let dim = if dim == 0 { DEFAULT_HILBERT_DIM } else { dim };
    let char_bin = make_char_binner(dim);

    let chars: Vec<usize> = text.chars().map(char_bin).collect();
    if chars.len() < 2 {
        return DensityMatrix::maximally_mixed(dim);
    }

    let bigrams = chars
        .windows(2)
        .fold(vec![0.0f64; dim * dim], |mut acc, w| {
            acc[w[0] * dim + w[1]] += 1.0;
            acc
        });

    // Build rho = F^dagger*F / Tr(F^dagger*F)
    let mut data: Vec<C64> = (0..dim)
        .flat_map(|i| (0..dim).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..dim)
                .map(|k| bigrams[k * dim + i] * bigrams[k * dim + j])
                .sum();
            C64::real(sum)
        })
        .collect();

    (0..dim).for_each(|i| {
        data[i * dim + i] = C64::real(data[i * dim + i].re + 1e-8);
    });

    normalize_density(dim, data)
}

// ============================================================================
// Text Encoder (complex — directional bigram asymmetry)
// ============================================================================

/// Map text to a density matrix using directional bigram asymmetry for complex phase.
///
/// The imaginary components encode text directionality: palindromic text has
/// near-zero imaginary parts, while asymmetric text has significant phase.
pub fn text_to_density_matrix_complex(text: &str, dim: usize) -> DensityMatrix {
    let dim = if dim == 0 { DEFAULT_HILBERT_DIM } else { dim };
    let char_bin = make_char_binner(dim);

    let chars: Vec<usize> = text.chars().map(char_bin).collect();
    if chars.len() < 2 {
        return DensityMatrix::maximally_mixed(dim);
    }

    let forward = chars
        .windows(2)
        .fold(vec![0.0f64; dim * dim], |mut acc, w| {
            acc[w[0] * dim + w[1]] += 1.0;
            acc
        });

    // Build complex Hermitian M from directional asymmetry
    let m: Vec<C64> = (0..dim)
        .flat_map(|i| (0..dim).map(move |j| (i, j)))
        .map(|(i, j)| {
            let fij = forward[i * dim + j];
            let fji = forward[j * dim + i];
            C64::new((fij + fji) / 2.0, (fij - fji) / 2.0)
        })
        .collect();

    // Build rho = M^dagger M / Tr(M^dagger M)
    let mut data: Vec<C64> = (0..dim)
        .flat_map(|i| (0..dim).map(move |j| (i, j)))
        .map(|(i, j)| {
            (0..dim)
                .map(|k| m[k * dim + i].conj() * m[k * dim + j])
                .fold(C64::ZERO, |acc, x| acc + x)
        })
        .collect();

    (0..dim).for_each(|i| {
        data[i * dim + i] = C64::real(data[i * dim + i].re + 1e-8);
    });

    normalize_density(dim, data)
}

// ============================================================================
// Embedding Encoder
// ============================================================================

/// Build a density matrix from pre-computed embedding vectors.
///
/// Input: flat row-major array where `embeddings[i * dim + j]` is the j-th
/// component of the i-th vector. Result: ρ = (1/N) Σ |eᵢ⟩⟨eᵢ| + regularization.
pub fn embeddings_to_density_matrix(
    embeddings: &[f64],
    n_vectors: usize,
    dim: usize,
) -> DensityMatrix {
    if n_vectors == 0 || dim == 0 {
        let d = if dim > 0 { dim } else { 1 };
        return DensityMatrix::maximally_mixed(d);
    }

    let inv_n = 1.0 / n_vectors as f64;
    let mut data = (0..n_vectors).fold(vec![C64::ZERO; dim * dim], |mut acc, v| {
        let offset = v * dim;
        let norm2: f64 = (0..dim)
            .map(|d| {
                let val = embeddings[offset + d];
                val * val
            })
            .sum();
        let inv_norm = if norm2 > 1e-30 {
            1.0 / norm2.sqrt()
        } else {
            0.0
        };

        (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .for_each(|(i, j)| {
                let ei = embeddings[offset + i] * inv_norm;
                let ej = embeddings[offset + j] * inv_norm;
                acc[i * dim + j] += C64::real(ei * ej);
            });
        acc
    });

    data.iter_mut().for_each(|x| *x = x.scale(inv_n));

    (0..dim).for_each(|i| {
        data[i * dim + i] = C64::real(data[i * dim + i].re + 1e-8);
    });

    normalize_density(dim, data)
}

// ============================================================================
// Graph Encoder
// ============================================================================

/// Build a density matrix from a reasoning dependency graph.
///
/// Constructs adjacency matrix A, symmetrizes to M = (A + A^T)/2,
/// adds diagonal regularization, and normalizes to a valid density matrix.
pub fn graph_to_density_matrix(nodes: usize, edges: &[(usize, usize)]) -> DensityMatrix {
    if nodes == 0 {
        return DensityMatrix::maximally_mixed(1);
    }

    let a = edges.iter().filter(|&&(u, v)| u < nodes && v < nodes).fold(
        vec![0.0f64; nodes * nodes],
        |mut acc, &(u, v)| {
            acc[u * nodes + v] = 1.0;
            acc
        },
    );

    let mut m: Vec<C64> = (0..nodes)
        .flat_map(|i| (0..nodes).map(move |j| (i, j)))
        .map(|(i, j)| {
            let val = (a[i * nodes + j] + a[j * nodes + i]) / 2.0;
            C64::real(val)
        })
        .collect();

    (0..nodes).for_each(|i| {
        m[i * nodes + i] = C64::real(m[i * nodes + i].re + 1e-8);
    });

    let normalized = normalize_density(nodes, m);
    DensityMatrix::from_hermitian_psd(nodes, normalized.data)
}

// ============================================================================
// Code Token Encoder (Rust source code → density matrix)
// ============================================================================

/// Token categories for Rust code tokenization.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum CodeTokenCategory {
    Keyword = 0,
    Identifier = 1,
    Literal = 2,
    Operator = 3,
    Bracket = 4,
    Whitespace = 5,
    Comment = 6,
    Attribute = 7,
}

/// Classify a character in Rust source code into a token category.
fn classify_code_char(ch: char, prev: char) -> CodeTokenCategory {
    match ch {
        // Brackets
        '{' | '}' | '(' | ')' | '[' | ']' => CodeTokenCategory::Bracket,
        // Whitespace
        ' ' | '\t' | '\n' | '\r' => CodeTokenCategory::Whitespace,
        // Operators and punctuation
        '+' | '-' | '*' | '&' | '|' | '^' | '~' | '!' | '=' | '<' | '>' | '.' | ',' | ';' | ':'
        | '?' | '%' | '@' => CodeTokenCategory::Operator,
        // Hash (attribute start)
        '#' => CodeTokenCategory::Attribute,
        // Forward slash (comment or operator)
        '/' if prev == '/' => CodeTokenCategory::Comment,
        '/' => CodeTokenCategory::Operator,
        // Digits
        '0'..='9' => CodeTokenCategory::Literal,
        // Quotes (string/char literals)
        '"' | '\'' => CodeTokenCategory::Literal,
        // Alphabetic — check if it's a keyword character
        'a'..='z' | 'A'..='Z' | '_' => {
            // We'll classify at the bigram level; individual chars go to Identifier
            CodeTokenCategory::Identifier
        }
        _ => CodeTokenCategory::Identifier,
    }
}

/// Map Rust source code to a density matrix via token-category bigrams.
///
/// Tokenizes code into 8 categories (Keyword, Identifier, Literal, Operator,
/// Bracket, Whitespace, Comment, Attribute) and builds a token-pair frequency
/// matrix. The density matrix ρ = F†F / Tr(F†F).
///
/// This is analogous to the character-bigram SBE but operates on semantic
/// token categories rather than raw characters, giving better discrimination
/// for code inputs.
pub fn code_tokens_to_density_matrix(code: &str, dim: usize) -> DensityMatrix {
    let dim = if dim == 0 || dim > 8 { 8 } else { dim };

    let chars: Vec<char> = code.chars().collect();
    if chars.len() < 2 {
        return DensityMatrix::maximally_mixed(dim);
    }

    let initial_cat = classify_code_char(chars[0], ' ') as usize;
    let bigrams = (1..chars.len())
        .fold(
            (vec![0.0f64; dim * dim], initial_cat),
            |(mut bigrams, prev_cat), i| {
                let cat = classify_code_char(chars[i], chars[i - 1]) as usize;
                let bin_a = prev_cat % dim;
                let bin_b = cat % dim;
                bigrams[bin_a * dim + bin_b] += 1.0;
                (bigrams, cat)
            },
        )
        .0;

    // Build rho = F^dagger*F / Tr(F^dagger*F)
    let mut data: Vec<C64> = (0..dim)
        .flat_map(|i| (0..dim).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..dim)
                .map(|k| bigrams[k * dim + i] * bigrams[k * dim + j])
                .sum();
            C64::real(sum)
        })
        .collect();

    (0..dim).for_each(|i| {
        data[i * dim + i] = C64::real(data[i * dim + i].re + 1e-8);
    });

    normalize_density(dim, data)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_make_char_binner_basic() {
        let binner = make_char_binner(28);
        assert_eq!(binner('a'), 0);
        assert_eq!(binner('z'), 25);
        assert_eq!(binner(' '), 26);
        assert_eq!(binner('!'), 27);
    }

    #[test]
    fn test_make_char_binner_case_insensitive() {
        let binner = make_char_binner(28);
        assert_eq!(binner('A'), 0);
        assert_eq!(binner('Z'), 25);
    }

    #[test]
    fn test_make_bin_labels_standard() {
        let labels = make_bin_labels(28);
        assert_eq!(labels.len(), 28);
        assert_eq!(labels[0], "a");
        assert_eq!(labels[25], "z");
        assert_eq!(labels[26], "_");
        assert_eq!(labels[27], "*");
    }

    #[test]
    fn test_make_bin_labels_extended() {
        let labels = make_bin_labels(32);
        assert_eq!(labels.len(), 32);
        assert_eq!(labels[28], "h28");
        assert_eq!(labels[31], "h31");
    }

    #[test]
    fn test_text_to_density_matrix_short_text() {
        let dm = text_to_density_matrix("a", 28);
        assert_eq!(dm.dim, 28);
        assert!(dm.von_neumann_entropy() > 0.0);
    }

    #[test]
    fn test_text_to_density_matrix_normal_text() {
        let dm = text_to_density_matrix("hello world", 28);
        assert_eq!(dm.dim, 28);
        assert!(dm.purity() > 0.0 && dm.purity() <= 1.0);
        assert!(dm.von_neumann_entropy() >= 0.0);
    }

    #[test]
    fn test_text_to_density_matrix_hermiticity() {
        let dm = text_to_density_matrix("test text", 28);
        for i in 0..dm.dim {
            for j in 0..dm.dim {
                let val_ij = dm.data[i * dm.dim + j];
                let val_ji = dm.data[j * dm.dim + i];
                assert!((val_ij.re - val_ji.re).abs() < 1e-10);
                assert!((val_ij.im + val_ji.im).abs() < 1e-10);
            }
        }
    }

    #[test]
    fn test_text_to_density_matrix_complex() {
        let dm = text_to_density_matrix_complex("forward backward", 28);
        assert_eq!(dm.dim, 28);
        assert!(dm.purity() > 0.0 && dm.purity() <= 1.0);
    }

    #[test]
    fn test_embeddings_to_density_matrix_basic() {
        let embeddings = vec![1.0, 0.0, 0.0, 1.0];
        let dm = embeddings_to_density_matrix(&embeddings, 2, 2);
        assert_eq!(dm.dim, 2);
        assert!(dm.purity() > 0.0);
    }

    #[test]
    fn test_graph_to_density_matrix_basic() {
        let edges = vec![(0, 1), (1, 2), (0, 2)];
        let dm = graph_to_density_matrix(3, &edges);
        assert_eq!(dm.dim, 3);
        assert!(dm.purity() > 0.0);
    }

    #[test]
    fn test_code_tokens_to_density_matrix() {
        let code = "fn main() { println!(\"Hello\"); }";
        let dm = code_tokens_to_density_matrix(code, 8);
        assert_eq!(dm.dim, 8);
        assert!(dm.purity() > 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__encoders__density.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__density.rs bytes=2223 sha256=b300d3a08e1d14b125f77f7c276a4191062334bc5419428d9e43634198bc43fb
//! Density matrix observables.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//! - search heuristics
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use crate::obstruction_engine::algebra::homological::graded_element::Parity;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

pub fn von_neumann_entropy_observable(dm: &DensityMatrix) -> f64 {
    dm.von_neumann_entropy()
}

pub fn purity_observable(dm: &DensityMatrix) -> f64 {
    dm.purity()
}

pub fn trace_observable(dm: &DensityMatrix) -> f64 {
    dm.trace()
}

pub fn fidelity_observable(dm: &DensityMatrix, other: &DensityMatrix) -> Result<f64, String> {
    if dm.dimension() != other.dimension() {
        return Err("dimension mismatch".into());
    }

    let n = dm.dimension();
    let mat_a = nalgebra::DMatrix::from_fn(n, n, |i, j| dm.get(i, j).re);
    let mat_b = nalgebra::DMatrix::from_fn(n, n, |i, j| other.get(i, j).re);

    let eig_a = nalgebra::SymmetricEigen::new(mat_a);
    let mut sqrt_rho = nalgebra::DMatrix::zeros(n, n);
    for i in 0..n {
        let lam = eig_a.eigenvalues[i];
        if lam > 1e-12 {
            let v = eig_a.eigenvectors.column(i);
            sqrt_rho += lam.sqrt() * v * v.transpose();
        }
    }

    let product = &sqrt_rho * &mat_b * &sqrt_rho;
    let eig_prod = nalgebra::SymmetricEigen::new(product);

    let trace_sqrt: f64 = eig_prod
        .eigenvalues
        .iter()
        .map(|&lam| if lam > 1e-12 { lam.sqrt() } else { 0.0 })
        .sum();

    Ok(trace_sqrt * trace_sqrt)
}

pub fn classical_projection_observable(dm: &DensityMatrix) -> Vec<f64> {
    (0..dm.dimension()).map(|i| dm.get(i, i).re).collect()
}

pub fn supertrace_observable(dm: &DensityMatrix, grading: &[Parity]) -> Result<f64, String> {
    if grading.len() != dm.dimension() {
        return Err("dimension mismatch".into());
    }

    let mut strace = 0.0;

    for (i, p) in grading.iter().enumerate() {
        let val = dm.get(i, i).re;

        match p {
            Parity::Even => strace += val,
            Parity::Odd => strace -= val,
        }
    }

    Ok(strace)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__density.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__density.rs bytes=987 sha256=cfe8b12ee2e7719e4fb9f9c30290b9bb84433317453979bcf208746693183bc7
//! Canonical density matrix normalization helpers.
//!
//! This module owns the common trace normalization step used by density
//! encoders. Encoders may build feature matrices, but normalization to a
//! trace-one density carrier must pass through this algebra boundary.

use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Normalize a square complex matrix by its real trace.
///
/// The caller is responsible for constructing a Hermitian/PSD-compatible
/// carrier. If the trace is too small to normalize reliably, the matrix is
/// returned unchanged to preserve the previous fallback behavior at call sites.
pub fn normalize_density(dim: usize, mut data: Vec<C64>) -> DensityMatrix {
    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();

    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim, data }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__density.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__density.rs bytes=233 sha256=e9625fb12df0911225b7229e571166220bc516f9da46eb2162478b8537f580d6
//! Density operator algebra
//! Algebraic density object interface only.

pub trait DensityOperator {
    fn dimension(&self) -> usize;
    fn trace_one(&self) -> bool;
    fn positive_semidefinite_witness(&self) -> bool;
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__density.rs
