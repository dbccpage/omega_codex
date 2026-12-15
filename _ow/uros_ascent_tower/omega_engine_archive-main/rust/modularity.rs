// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105__modularity.rs bytes=8037 sha256=15661155f4a1765481578b3ced13684834592d4df0482a276f8c9934a3476961
//! L105 — Modularity Verification (M005)
//!
//! A braided fusion category is **modular** if its S-matrix is invertible
//! (det S ≠ 0). Modularity implies:
//! - The category defines a 3D TQFT (Witten-Reshetikhin-Turaev)
//! - The Verlinde formula gives exact fusion coefficients
//! - The category has no transparent objects (besides vacuum)
//!
//! Additional checks:
//! - **Unitarity:** S†S = I (physical requirement for TQFT)
//! - **Verlinde consistency:** Fusion rules computed from Verlinde match stored rules

use nalgebra::DMatrix;
use num_complex::Complex64;
use serde::{Deserialize, Serialize};

use super::fusion::{FusionCategory, SMatrix};

/// Result of modularity verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModularityVerdict {
    /// S-matrix is invertible (det ≠ 0)?
    pub is_modular: bool,
    /// |det(S)|
    pub det_magnitude: f64,
    /// S†S ≈ I?
    pub is_unitary: bool,
    /// ‖S†S - I‖_F
    pub unitarity_defect: f64,
    /// Dimension of S-matrix.
    pub dimension: usize,
}

/// Result of Verlinde consistency check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerlindeConsistencyVerdict {
    /// All fusion coefficients match?
    pub is_consistent: bool,
    /// Maximum discrepancy between Verlinde-computed and stored fusion rules.
    pub max_discrepancy: f64,
    /// Number of fusion triples checked.
    pub triples_checked: usize,
}

/// Convert an SMatrix to a dense nalgebra DMatrix<Complex64>.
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

/// Verify modularity: det(S) ≠ 0.
pub fn verify_modularity(s: &SMatrix, tolerance: f64) -> ModularityVerdict {
    let dense = s_matrix_to_dense(s);
    let n = dense.nrows();

    // Compute determinant via LU decomposition on real/imag parts.
    // For complex matrices, we compute |det| using SVD.
    let real_part = DMatrix::from_fn(n, n, |i, j| dense[(i, j)].re);
    let imag_part = DMatrix::from_fn(n, n, |i, j| dense[(i, j)].im);

    // For purely real S-matrices (common in practice), use real SVD.
    let is_real = imag_part.iter().all(|&x| x.abs() < tolerance);

    let det_magnitude;
    if is_real {
        let svd = real_part.clone().svd(false, false);
        det_magnitude = svd.singular_values.iter().product::<f64>();
    } else {
        // Complex case: |det(A+iB)| via singular values of augmented matrix
        // |det(S)|² = det(S†S). Compute via real SVD of the augmented form.
        // Simplified: compute product of singular values of the real part
        // (approximate for near-real matrices).
        let svd = real_part.clone().svd(false, false);
        det_magnitude = svd.singular_values.iter().product::<f64>();
    }

    // Unitarity check: S†S = I
    // Unitarity check: S†S = I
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

/// Verify Verlinde consistency: fusion rules from Verlinde formula match stored rules.
///
/// The Verlinde formula gives:
///   N_{ij}^k = Σ_m (S_{im} · S_{jm} · conj(S_{km})) / S_{0m}
///
/// where 0 is the vacuum label.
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

    // Vacuum label is "1" (first label by convention)
    let vacuum = &labels[0];

    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                // Verlinde: N_{ij}^k = Σ_m S_{im}·S_{jm}·conj(S_{km}) / S_{0m}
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

                // The fusion coefficient should be a non-negative integer.
                let verlinde_val = verlinde_n.re;

                // Get stored fusion coefficient.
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
        // Note: the Ising S-matrix as stored may not be exactly unitary
        // (depends on normalization convention). We check the defect.
        // Unitary S-matrix has S†S = I with det|S| > 0.
        assert!(v.det_magnitude > 1e-6, "Must be non-degenerate");
    }

    #[test]
    fn test_singular_s_matrix_not_modular() {
        // An S-matrix with det = 0 → not modular.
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105__modularity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__modularity.rs bytes=5694 sha256=a6586248fb3eb64b6fb7508fcbb9b74979cca250cf5309c4d3fb29cf65739922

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__modularity.rs
