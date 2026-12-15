// SBE Trace Component
use nalgebra::DMatrix;
use num_complex::Complex;

pub struct SbeTrace {
    pub dim: usize,
    pub purity: f64,
    pub entropy_bits: f64,
    pub l1_coherence: f64,
    pub curvature: f64,
    pub minimal_area: f64,
    pub entanglement_entropy: f64,
    pub diagonal_probs: Vec<(char, f64)>,
    pub eigenvalues: Vec<f64>,
}

impl SbeTrace {
    pub fn new(matrix: &DMatrix<Complex<f64>>) -> Self {
        let dim = matrix.nrows();

        let mut total_trace = 0.0;
        let mut purity = 0.0;
        let mut l1_coherence = 0.0;

        let mut diagonal_probs = Vec::new();

        // Default characters map - this is a mock character map for QUIP 28D or SBE 364D
        let chars = "abcdefghijklmnopqrstuvwxyz_0123456789"
            .chars()
            .collect::<Vec<_>>();

        for i in 0..dim {
            for j in 0..dim {
                let cell = matrix[(i, j)];
                if i == j {
                    total_trace += cell.re;
                    purity += cell.re * cell.re + cell.im * cell.im;

                    let c = if i < chars.len() { chars[i] } else { ' ' };
                    diagonal_probs.push((c, cell.re));
                } else {
                    l1_coherence += cell.norm();
                    purity += cell.norm_sqr();
                }
            }
        }

        // Normalize if CPTP trace is missing
        if total_trace > 0.0 {
            for (_, p) in diagonal_probs.iter_mut() {
                *p /= total_trace;
            }
        } else {
            total_trace = 1.0;
        }

        // Compute eigenvalue spectrum for a Hermitian matrix
        let symmetric_matrix = nalgebra::DMatrix::from_fn(dim * 2, dim * 2, |r, c| {
            let i = r / 2;
            let j = c / 2;
            let val = matrix[(i, j)];
            if r % 2 == c % 2 {
                val.re
            } else if r % 2 == 0 {
                -val.im
            } else {
                val.im
            }
        });

        let sym_eig = symmetric_matrix.symmetric_eigen();
        let mut eigs_raw: Vec<f64> = sym_eig.eigenvalues.iter().copied().collect();
        eigs_raw.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

        // Deduplicate step_by(2) real-block embedding duplication
        let mut eigenvalues = Vec::new();
        for chunk in eigs_raw.chunks(2) {
            eigenvalues.push(chunk[0] / total_trace);
        }

        let mut entropy_bits = 0.0;
        for &lam in &eigenvalues {
            if lam > 1e-12 {
                entropy_bits -= lam * lam.log2();
            }
        }

        let curvature = -entropy_bits;
        let minimal_area = entropy_bits * std::f64::consts::PI * 2.5;
        let entanglement_entropy = l1_coherence / 2.0;

        Self {
            dim,
            purity: purity / (total_trace * total_trace),
            entropy_bits,
            l1_coherence: l1_coherence / total_trace,
            curvature,
            minimal_area,
            entanglement_entropy,
            diagonal_probs,
            eigenvalues,
        }
    }

    /// Construct from a real-valued density matrix (e.g. from QuantumDensityEngine::from_states).
    /// Treats all imaginary parts as zero.
    pub fn new_real(matrix: &DMatrix<f64>) -> Self {
        let dim = matrix.nrows();

        let mut total_trace = 0.0;
        let mut purity = 0.0;
        let mut l1_coherence = 0.0;

        let mut diagonal_probs = Vec::new();

        let chars = "abcdefghijklmnopqrstuvwxyz_0123456789"
            .chars()
            .collect::<Vec<_>>();

        for i in 0..dim {
            for j in 0..dim {
                let val = matrix[(i, j)];
                if i == j {
                    total_trace += val;
                    purity += val * val;

                    let c = if i < chars.len() { chars[i] } else { ' ' };
                    diagonal_probs.push((c, val));
                } else {
                    l1_coherence += val.abs();
                    purity += val * val;
                }
            }
        }

        if total_trace > 0.0 {
            for (_, p) in diagonal_probs.iter_mut() {
                *p /= total_trace;
            }
        } else {
            total_trace = 1.0;
        }

        // Eigenvalue spectrum via symmetric eigen decomposition (real matrix)
        let sym_eig = matrix.clone().symmetric_eigen();
        let mut eigenvalues: Vec<f64> = sym_eig.eigenvalues.iter().copied().collect();
        eigenvalues.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

        // Normalize by trace
        for ev in eigenvalues.iter_mut() {
            *ev /= total_trace;
        }

        let mut entropy_bits = 0.0;
        for &lam in &eigenvalues {
            if lam > 1e-12 {
                entropy_bits -= lam * lam.log2();
            }
        }

        let curvature = -entropy_bits;
        let minimal_area = entropy_bits * std::f64::consts::PI * 2.5;
        let entanglement_entropy = l1_coherence / 2.0;

        Self {
            dim,
            purity: purity / (total_trace * total_trace),
            entropy_bits,
            l1_coherence: l1_coherence / total_trace,
            curvature,
            minimal_area,
            entanglement_entropy,
            diagonal_probs,
            eigenvalues,
        }
    }

    pub fn render_markdown(&self) -> String {
        let mut out = String::new();

        out.push_str(&format!("### SBE Density Matrix\n\n"));
        out.push_str(&format!("**Dimension:** {}×{} | **Purity:** {:.6} | **Entropy:** {:.4} bits | **L1 Coherence:** {:.4}\n\n", 
            self.dim, self.dim, self.purity, self.entropy_bits, self.l1_coherence));

        out.push_str(&format!("### Holographic Bulk Projection\n\n"));
        out.push_str(&format!(
            "**Curvature:** {:.4} | **Minimal Area:** {:.4} | **Entanglement Entropy:** {:.4}\n\n",
            self.curvature, self.minimal_area, self.entanglement_entropy
        ));

        out.push_str("#### Diagonal (Character Probabilities)\n\n");
        out.push_str("| Bin | Prob | Distribution |\n");
        out.push_str("|-----|------|-------------|\n");

        let max_prob = self
            .diagonal_probs
            .iter()
            .map(|(_, p)| *p)
            .fold(0.0f64, f64::max);
        let mut filtered_bins = self.diagonal_probs.clone();
        filtered_bins.retain(|(_, p)| *p > 0.001); // Filter out near zero
        filtered_bins.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
        // Take top 15 components to avoid huge tables
        for (c, p) in filtered_bins.into_iter().take(15) {
            let bar_len = if max_prob > 0.0 {
                (20.0 * p / max_prob) as usize
            } else {
                0
            };
            let bar = "█".repeat(bar_len);

            // formatting key display
            let key = if c == ' ' {
                format!("`{}`", "space")
            } else {
                format!("`{}`", c)
            };
            out.push_str(&format!("| {} | {:.4} | {} |\n", key, p, bar));
        }
        out.push_str("\n");

        let non_zero_count = self.eigenvalues.iter().filter(|&&e| e > 1e-6).count();
        out.push_str(&format!(
            "#### Eigenvalue Spectrum ({} of {} non-zero)\n\n",
            non_zero_count, self.dim
        ));
        out.push_str("| # | λ | Weight |\n");
        out.push_str("|---|------|--------|\n");

        let max_eig = *self.eigenvalues.first().unwrap_or(&1.0);
        let mut count = 0;
        for (i, &eig) in self.eigenvalues.iter().enumerate() {
            if eig.abs() <= 1e-6 {
                continue;
            }
            let pct = eig * 100.0;
            let bar_len = if max_eig > 0.0 {
                (20.0 * eig / max_eig) as usize
            } else {
                0
            };
            let bar = "█".repeat(bar_len);
            out.push_str(&format!("| {} | {:.6} | {} {:.1}% |\n", i, eig, bar, pct));
            count += 1;
        }
        if non_zero_count > count {
            out.push_str(&format!(
                "| ... | ... | *({} more)* |\n",
                non_zero_count - count
            ));
        }

        out
    }
}
