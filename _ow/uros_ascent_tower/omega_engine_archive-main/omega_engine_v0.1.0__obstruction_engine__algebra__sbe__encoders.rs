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
