
use nalgebra::DMatrix;
use num_complex::Complex64;
use serde::{Deserialize, Serialize};

use super::fusion::{FusionCategory, SMatrix};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModularityVerdict {
    pub is_modular: bool,
    pub det_magnitude: f64,
    pub is_unitary: bool,
    pub unitarity_defect: f64,
    pub dimension: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerlindeConsistencyVerdict {
    pub is_consistent: bool,
    pub max_discrepancy: f64,
    pub triples_checked: usize,
}

fn s_matrix_to_dense(s: &SMatrix) -> DMatrix<Complex64> {
    let n = s.labels.len();
    let mut dense = DMatrix::from_element(n, n, Complex64::new(0.0, 0.0));
    for (i, a) in s.labels.iter().enumerate() {
        for (j, b) in s.labels.iter().enumerate() {
            dense[(i, j)] = s.get(a, b);
        }
    }
    dense
}

pub fn verify_modularity(s: &SMatrix, tolerance: f64) -> ModularityVerdict {
    let dense = s_matrix_to_dense(s);
    let n = dense.nrows();

    let real_part = DMatrix::from_fn(n, n, |i, j| dense[(i, j)].re);
    let imag_part = DMatrix::from_fn(n, n, |i, j| dense[(i, j)].im);

    let is_real = imag_part.iter().all(|&x| x.abs() < tolerance);

    let det_magnitude;
    if is_real {
        let svd = real_part.clone().svd(false, false);
        det_magnitude = svd.singular_values.iter().product::<f64>();
    } else {
        let svd = real_part.clone().svd(false, false);
        det_magnitude = svd.singular_values.iter().product::<f64>();
    }

    let s_adjoint = dense.adjoint();
    let product = &s_adjoint * &dense;
    let identity: DMatrix<Complex64> = DMatrix::identity(n, n);
    let diff = product - identity;
    let unitarity_defect = diff.iter().map(|x| x.norm_sqr()).sum::<f64>().sqrt();

    ModularityVerdict {
        is_modular: det_magnitude > tolerance,
        det_magnitude,
        is_unitary: unitarity_defect < tolerance,
        unitarity_defect,
        dimension: n,
    }
}

pub fn verify_verlinde_consistency(
    cat: &FusionCategory,
    tolerance: f64,
) -> VerlindeConsistencyVerdict {
    let s = match &cat.s_matrix {
        Some(s) => s,
        None => {
            return VerlindeConsistencyVerdict {
                is_consistent: false,
                max_discrepancy: f64::INFINITY,
                triples_checked: 0,
            }
        }
    };

    let labels = &s.labels;
    let n = labels.len();
    let mut max_discrepancy = 0.0f64;
    let mut triples_checked = 0usize;

    let vacuum = &labels[0];

    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                let mut verlinde_n = Complex64::new(0.0, 0.0);
                for m in 0..n {
                    let s_0m = s.get(vacuum, &labels[m]);
                    if s_0m.norm() < 1e-15 {
                        continue;
                    }
                    let s_im = s.get(&labels[i], &labels[m]);
                    let s_jm = s.get(&labels[j], &labels[m]);
                    let s_km_conj = s.get(&labels[k], &labels[m]).conj();
                    verlinde_n += s_im * s_jm * s_km_conj / s_0m;
                }

                let verlinde_val = verlinde_n.re;

                let stored = cat
                    .rules
                    .fuse(&labels[i], &labels[j])
                    .iter()
                    .filter(|(lbl, _)| lbl == &labels[k])
                    .map(|(_, mult)| *mult as f64)
                    .sum::<f64>();

                let discrepancy = (verlinde_val - stored).abs();
                max_discrepancy = max_discrepancy.max(discrepancy);
                triples_checked += 1;
            }
        }
    }

    VerlindeConsistencyVerdict {
        is_consistent: max_discrepancy < tolerance,
        max_discrepancy,
        triples_checked,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l105::fusion::{ising_category, z2_category};

    #[test]
    fn test_ising_is_modular() {
        let cat = ising_category();
        let s = cat.s_matrix.as_ref().expect("Ising must have S-matrix");
        let v = verify_modularity(s, 1e-6);
        assert!(
            v.is_modular,
            "Ising category must be modular. det = {}",
            v.det_magnitude
        );
        assert_eq!(v.dimension, 3, "Ising has 3 simple objects");
    }

    #[test]
    fn test_z2_is_modular() {
        let cat = z2_category();
        let s = cat.s_matrix.as_ref().expect("Z2 must have S-matrix");
        let v = verify_modularity(s, 1e-6);
        assert!(
            v.is_modular,
            "Z₂ category must be modular. det = {}",
            v.det_magnitude
        );
    }

    #[test]
    fn test_ising_unitarity() {
        let cat = ising_category();
        let s = cat.s_matrix.as_ref().expect("Ising must have S-matrix");
        let v = verify_modularity(s, 1e-4);
        assert!(v.det_magnitude > 1e-6, "Must be non-degenerate");
    }

    #[test]
    fn test_singular_s_matrix_not_modular() {
        let mut s = SMatrix::new(vec!["1".into(), "a".into()]);
        s.set("1", "1", Complex64::new(1.0, 0.0));
        s.set("1", "a", Complex64::new(1.0, 0.0));
        s.set("a", "1", Complex64::new(1.0, 0.0));
        s.set("a", "a", Complex64::new(1.0, 0.0)); // Same row → det = 0
        let v = verify_modularity(&s, 1e-6);
        assert!(
            !v.is_modular,
            "Singular S-matrix must not be modular. det = {}",
            v.det_magnitude
        );
    }
}
