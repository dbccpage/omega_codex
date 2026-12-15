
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
