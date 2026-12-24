

pub fn minimal_model_central_charge(p: u32, q: u32) -> f64 {
    let pf = p as f64;
    let qf = q as f64;
    1.0 - 6.0 * (pf - qf).powi(2) / (pf * qf)
}

pub fn minimal_model_weight(p: u32, q: u32, r: u32, s: u32) -> f64 {
    let pf = p as f64;
    let qf = q as f64;
    let rf = r as f64;
    let sf = s as f64;
    let numerator = (rf * pf - sf * qf).powi(2) - (pf - qf).powi(2);
    numerator / (4.0 * pf * qf)
}

pub fn minimal_model_num_primaries(p: u32, q: u32) -> u32 {
    (p - 1) * (q - 1) / 2
}

pub fn is_unitary_minimal_model(p: u32, q: u32) -> bool {
    p == q + 1
}

pub mod ising {
    pub const C: f64 = 0.5;

    pub const WEIGHTS: [f64; 3] = [0.0, 0.5, 0.0625];

    pub const LABELS: [&str; 3] = ["1 (identity)", "epsilon (energy)", "sigma (spin)"];
}

#[derive(Debug, Clone)]
pub struct OPEData {
    pub weights: Vec<f64>,
    pub coefficients: Vec<f64>,
    pub num_primaries: usize,
}

impl OPEData {
    pub fn coefficient(&self, i: usize, j: usize, k: usize) -> f64 {
        let n = self.num_primaries;
        if i < n && j < n && k < n {
            self.coefficients[i * n * n + j * n + k]
        } else {
            0.0
        }
    }
}

pub fn conformal_block_leading(h: f64, u: f64) -> f64 {
    if u <= 0.0 || u >= 1.0 {
        return 0.0;
    }
    u.powf(h)
}

pub fn crossing_channel_sum(ope: &OPEData, i: usize, j: usize, u: f64) -> f64 {
    let mut total = 0.0;
    for k in 0..ope.num_primaries {
        let c = ope.coefficient(i, j, k);
        let g = conformal_block_leading(ope.weights[k], u);
        total += c * c * g;
    }
    total
}

pub fn crossing_residual(
    ope: &OPEData,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    u: f64,
    v: f64,
) -> f64 {
    let lhs = crossing_channel_sum(ope, i, j, u) + crossing_channel_sum(ope, i, j, v);
    let rhs = crossing_channel_sum(ope, k, l, v) + crossing_channel_sum(ope, k, l, u);
    (lhs - rhs).abs()
}

#[derive(Debug, Clone)]
pub struct ModularSMatrix {
    pub entries: Vec<Vec<f64>>,
    pub n: usize,
}

impl ModularSMatrix {
    pub fn is_unitary(&self, tol: f64) -> bool {
        for i in 0..self.n {
            for j in 0..self.n {
                let mut dot = 0.0;
                for k in 0..self.n {
                    dot += self.entries[k][i] * self.entries[k][j];
                }
                let expected = if i == j { 1.0 } else { 0.0 };
                if (dot - expected).abs() > tol {
                    return false;
                }
            }
        }
        true
    }
}

pub fn verlinde_coefficient(s_matrix: &ModularSMatrix, i: usize, j: usize, k: usize) -> f64 {
    let mut result = 0.0;
    for l in 0..s_matrix.n {
        let s_0l = s_matrix.entries[0][l];
        if s_0l.abs() < 1e-30 {
            continue;
        }
        result += s_matrix.entries[i][l] * s_matrix.entries[j][l] * s_matrix.entries[k][l] / s_0l;
    }
    result
}

pub fn verlinde_coefficients_valid(s_matrix: &ModularSMatrix, tol: f64) -> bool {
    for i in 0..s_matrix.n {
        for j in 0..s_matrix.n {
            for k in 0..s_matrix.n {
                let n = verlinde_coefficient(s_matrix, i, j, k);
                if n < -tol {
                    return false;
                }
                let rounded = n.round();
                if (n - rounded).abs() > tol {
                    return false;
                }
            }
        }
    }
    true
}

pub fn c_theorem_satisfied(c_uv: f64, c_ir: f64) -> bool {
    c_uv >= c_ir - 1e-14 // allow small numerical tolerance
}

pub fn unitarity_bound_satisfied(c: f64) -> bool {
    c >= -1e-14
}

pub fn h1_cft_crossing(
    ope: &OPEData,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    u: f64,
    v: f64,
) -> f64 {
    crossing_residual(ope, i, j, k, l, u, v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ising_central_charge() {
        let c = minimal_model_central_charge(4, 3);
        assert!(
            (c - 0.5).abs() < 1e-10,
            "Ising model c should be 1/2, got {}",
            c
        );
    }

    #[test]
    fn test_ising_primaries() {
        assert_eq!(minimal_model_num_primaries(4, 3), 3);

        let h_11 = minimal_model_weight(4, 3, 1, 1);
        assert!(
            h_11.abs() < 1e-10,
            "Identity weight should be 0, got {}",
            h_11
        );

        let h_12 = minimal_model_weight(4, 3, 1, 2);
        assert!(
            (h_12 - 0.5).abs() < 1e-10,
            "Energy weight should be 1/2, got {}",
            h_12
        );

        let h_22 = minimal_model_weight(4, 3, 2, 2);
        assert!(
            (h_22 - 1.0 / 16.0).abs() < 1e-10,
            "Spin weight should be 1/16, got {}",
            h_22
        );
    }

    #[test]
    fn test_unitary_minimal_model() {
        assert!(is_unitary_minimal_model(4, 3)); // Ising
        assert!(is_unitary_minimal_model(5, 4)); // Tricritical Ising
        assert!(is_unitary_minimal_model(6, 5)); // 3-state Potts
        assert!(!is_unitary_minimal_model(5, 3)); // Non-unitary
    }

    #[test]
    fn test_c_theorem() {
        assert!(c_theorem_satisfied(1.0, 0.5));
        assert!(!c_theorem_satisfied(0.5, 1.0));
    }

    #[test]
    fn test_s_matrix_unitarity() {
        let s2 = 2.0_f64.sqrt();
        let s_matrix = ModularSMatrix {
            entries: vec![
                vec![0.5, 0.5, 0.5 * s2],
                vec![0.5, 0.5, -0.5 * s2],
                vec![0.5 * s2, -0.5 * s2, 0.0],
            ],
            n: 3,
        };
        assert!(s_matrix.is_unitary(1e-10), "Ising S-matrix must be unitary");
    }

    #[test]
    fn test_verlinde_non_negative_integers() {
        let s2 = 2.0_f64.sqrt();
        let s_matrix = ModularSMatrix {
            entries: vec![
                vec![0.5, 0.5, 0.5 * s2],
                vec![0.5, 0.5, -0.5 * s2],
                vec![0.5 * s2, -0.5 * s2, 0.0],
            ],
            n: 3,
        };

        assert!(
            verlinde_coefficients_valid(&s_matrix, 1e-8),
            "All Verlinde coefficients must be non-negative integers"
        );

        let n_sigma_sigma_id = verlinde_coefficient(&s_matrix, 2, 2, 0);
        assert!(
            (n_sigma_sigma_id - 1.0).abs() < 1e-8,
            "sigma x sigma -> identity should have coefficient 1, got {}",
            n_sigma_sigma_id
        );
    }

    #[test]
    fn test_unitarity_bound() {
        assert!(unitarity_bound_satisfied(0.5)); // Ising
        assert!(unitarity_bound_satisfied(0.0)); // Trivial
        assert!(!unitarity_bound_satisfied(-0.1)); // Non-unitary would violate
    }
}
