// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__encoders.rs bytes=13546 sha256=2ea93cd3c893f6c75928e3d2629c6710f372e1b539c36669518e3e4c615e6419
//! Data → Density Matrix encoder functors.
//!
//! Each encoder is a functor F: DataSpace → D(H) mapping raw data
//! (text, embeddings, graphs) into density matrix representations.
//!
//! ```text
//! F(text) = ρ_text       (bigram statistics)
//! F(embeddings) = ρ_embed (mixture of outer products)
//! F(graph) = ρ_graph     (adjacency kernel)
//! ```

use super::complex::C64;
use super::density_matrix::DensityMatrix;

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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

    DensityMatrix { dim, data }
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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim, data }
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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim, data }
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

    let tr: f64 = (0..nodes).map(|i| m[i * nodes + i].re).sum();
    if tr > 1e-30 {
        m.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix::from_hermitian_psd(nodes, m)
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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

    DensityMatrix { dim, data }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__encoders.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__encoders.rs bytes=9031 sha256=6cb1ff9a1f09efb6a692c2e05757dd8a554e394b810b3c88a94580fc0699fd3c

use super::complex::C64;
use super::density_matrix::DensityMatrix;

pub const DEFAULT_HILBERT_DIM: usize = 28;

pub const MIN_RELIABLE_TEXT_LEN: usize = 50;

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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

    DensityMatrix { dim, data }
}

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

    let m: Vec<C64> = (0..dim)
        .flat_map(|i| (0..dim).map(move |j| (i, j)))
        .map(|(i, j)| {
            let fij = forward[i * dim + j];
            let fji = forward[j * dim + i];
            C64::new((fij + fji) / 2.0, (fij - fji) / 2.0)
        })
        .collect();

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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim, data }
}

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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim, data }
}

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

    let tr: f64 = (0..nodes).map(|i| m[i * nodes + i].re).sum();
    if tr > 1e-30 {
        m.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix::from_hermitian_psd(nodes, m)
}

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

fn classify_code_char(ch: char, prev: char) -> CodeTokenCategory {
    match ch {
        '{' | '}' | '(' | ')' | '[' | ']' => CodeTokenCategory::Bracket,
        ' ' | '\t' | '\n' | '\r' => CodeTokenCategory::Whitespace,
        '+' | '-' | '*' | '&' | '|' | '^' | '~' | '!' | '=' | '<' | '>' | '.' | ',' | ';' | ':'
        | '?' | '%' | '@' => CodeTokenCategory::Operator,
        '#' => CodeTokenCategory::Attribute,
        '/' if prev == '/' => CodeTokenCategory::Comment,
        '/' => CodeTokenCategory::Operator,
        '0'..='9' => CodeTokenCategory::Literal,
        '"' | '\'' => CodeTokenCategory::Literal,
        'a'..='z' | 'A'..='Z' | '_' => {
            CodeTokenCategory::Identifier
        }
        _ => CodeTokenCategory::Identifier,
    }
}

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

    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

    DensityMatrix { dim, data }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__encoders.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__sbe__encoders.rs bytes=3304 sha256=a4e53e722af5c2e133ab469913a90cc3f32b48ea2b914a426acb72bf7a25f901
use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;
use nalgebra::DMatrix;

/// Default character binning mapping characters to a 28-dimensional space.
pub fn default_char_binner(c: char) -> usize {
    if c.is_ascii_lowercase() {
        (c as u8 - b'a') as usize
    } else if c.is_ascii_uppercase() {
        (c as u8 - b'A') as usize
    } else if c == ' ' {
        26
    } else {
        27 // Catch-all for punctuation and special characters
    }
}

/// Converts a text sequence into a real-formulated density matrix.
pub fn text_to_density_matrix(text: &str, dim: usize) -> DensityMatrix {
    let binner = default_char_binner;
    let mut f_mat = DMatrix::<f64>::zeros(dim, dim);

    let chars: Vec<char> = text.chars().collect();
    if chars.len() > 1 {
        for w in chars.windows(2) {
            let src = binner(w[0]);
            let dst = binner(w[1]);
            if src < dim && dst < dim {
                f_mat[(src, dst)] += 1.0;
            }
        }
    }

    // Compute Gram operator G = F^T * F
    let g_mat = f_mat.transpose() * f_mat;

    let mut data = Vec::with_capacity(dim * dim);
    for i in 0..dim {
        for j in 0..dim {
            // Apply tiny 1e-8 regularization factor to ensure physical strictness
            let val = if i == j {
                g_mat[(i, j)] + 1e-8
            } else {
                g_mat[(i, j)]
            };
            data.push(C64::real(val));
        }
    }

    // Reconstruct valid Density Matrix directly (handles normalization safely)
    DensityMatrix::from_hermitian_psd(dim, data)
}

/// Converts a text sequence into an asymmetry-encoded complex density matrix.
pub fn text_to_density_matrix_complex(text: &str, dim: usize) -> DensityMatrix {
    let binner = default_char_binner;
    let mut f_mat = DMatrix::<f64>::zeros(dim, dim);

    let chars: Vec<char> = text.chars().collect();
    if chars.len() > 1 {
        for w in chars.windows(2) {
            let src = binner(w[0]);
            let dst = binner(w[1]);
            if src < dim && dst < dim {
                f_mat[(src, dst)] += 1.0;
            }
        }
    }

    // M_{ij} = (F_{ij} + F_{ji})/2 + i·(F_{ij} - F_{ji})/2
    let mut m_mat = vec![C64::ZERO; dim * dim];
    for i in 0..dim {
        for j in 0..dim {
            let sym = (f_mat[(i, j)] + f_mat[(j, i)]) / 2.0;
            let antisym = (f_mat[(i, j)] - f_mat[(j, i)]) / 2.0;
            m_mat[i * dim + j] = C64::new(sym, antisym);
        }
    }

    // Compute trace formulation: ρ ~ M†M / Tr(M†M)
    let mut rho_data = vec![C64::ZERO; dim * dim];
    for i in 0..dim {
        for j in 0..dim {
            let mut sum = C64::ZERO;
            for k in 0..dim {
                // M†_{ik} = M_{ki}.conj()
                let m_dagger_ik = m_mat[k * dim + i].conj();
                let m_kj = m_mat[k * dim + j];
                sum = sum + m_dagger_ik * m_kj;
            }
            if i == j {
                sum.re += 1e-8; // Regularization
            }
            rho_data[i * dim + j] = sum;
        }
    }

    DensityMatrix::from_hermitian_psd(dim, rho_data)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__sbe__encoders.rs
