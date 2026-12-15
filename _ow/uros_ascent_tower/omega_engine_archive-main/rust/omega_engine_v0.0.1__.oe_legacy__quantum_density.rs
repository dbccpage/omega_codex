
use crate::ascent::lambdas::l097::linear::Parity;
use nalgebra::{DMatrix, DVector, SymmetricEigen};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct DensityMatrix {
    pub rho: DMatrix<f64>,
}

impl DensityMatrix {
    #[must_use]
    pub fn from_states(states: &[Vec<f64>]) -> Option<Self> {
        if states.is_empty() {
            return None;
        }
        let dim = states[0].len();
        let k = states.len() as f64;

        let mut rho = DMatrix::zeros(dim, dim);
        {
            let mut __iter = (states).into_iter();
            loop {
                match __iter.next() {
                    Some(vec_data) => {
                        if vec_data.len() != dim {
                            return None; // Dimension mismatch
                        }
                        let state = DVector::from_vec(vec_data.clone());
                        rho += &state * state.transpose();
                    }
                    None => break,
                }
            }
        }
        rho /= k;

        let result = Self { rho };
        debug_assert!(
            result.is_valid(),
            "DensityMatrix::from_states produced invalid density matrix: \
             trace={:.6}, is_hermitian={}, is_psd={}",
            result.trace(),
            result.is_hermitian(),
            result.is_positive_semidefinite()
        );
        Some(result)
    }

    #[must_use]
    pub fn von_neumann_entropy(&self) -> f64 {
        let eig = SymmetricEigen::new(self.rho.clone());
        let mut entropy = 0.0;
        {
            let mut __iter = (eig.eigenvalues.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some(lambda) => {
                        let lam = lambda.max(0.0); // Clamp negative eigenvalues from numerical error
                        if lam > 1e-12 {
                            entropy -= lam * lam.ln();
                        }
                    }
                    None => break,
                }
            }
        }
        entropy
    }

    #[must_use]
    pub fn entropy_bits(&self) -> f64 {
        self.von_neumann_entropy() / std::f64::consts::LN_2
    }

    #[must_use]
    pub fn purity(&self) -> f64 {
        self.rho.iter().map(|x| x * x).sum()
    }

    #[must_use]
    pub fn fidelity_to_pure(&self, pure_state: &[f64]) -> f64 {
        let psi = DVector::from_row_slice(pure_state);
        if psi.len() != self.rho.nrows() {
            return 0.0;
        }
        let prod = &self.rho * &psi;
        psi.dot(&prod)
    }

    #[must_use]
    pub fn fidelity(&self, other: &DensityMatrix) -> f64 {
        if self.rho.nrows() != other.rho.nrows() {
            return 0.0;
        }
        let eig = SymmetricEigen::new(self.rho.clone());
        let n = eig.eigenvalues.len();
        let mut sqrt_rho = DMatrix::zeros(n, n);
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let lambda = eig.eigenvalues[i];
                        if lambda > 1e-12 {
                            let eigvec = eig.eigenvectors.column(i);
                            sqrt_rho += lambda.sqrt() * eigvec * eigvec.transpose();
                        }
                    }
                    None => break,
                }
            }
        }
        let product = &sqrt_rho * &other.rho * &sqrt_rho;
        let eig2 = SymmetricEigen::new(product);
        let trace_sqrt: f64 = eig2
            .eigenvalues
            .iter()
            .map(|&lam| if lam > 1e-12 { lam.sqrt() } else { 0.0 })
            .sum();
        trace_sqrt * trace_sqrt
    }

    #[must_use]
    pub fn dimension(&self) -> usize {
        self.rho.nrows()
    }

    #[must_use]
    pub fn trace(&self) -> f64 {
        (0..self.rho.nrows()).map(|i| self.rho[(i, i)]).sum()
    }

    #[must_use]
    pub fn is_valid(&self) -> bool {
        self.is_hermitian() && self.trace_is_one() && self.is_positive_semidefinite()
    }

    pub fn is_hermitian(&self) -> bool {
        let tol = 1e-10;
        let n = self.rho.nrows();
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = ((i + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if (self.rho[(i, j)] - self.rho[(j, i)]).abs() > tol {
                                        return false;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }

    pub fn trace_is_one(&self) -> bool {
        let tol = 1e-10;
        (self.trace() - 1.0).abs() < tol
    }

    pub fn is_positive_semidefinite(&self) -> bool {
        let tol = 1e-10;
        let eig = SymmetricEigen::new(self.rho.clone());
        eig.eigenvalues.iter().all(|&lambda| lambda > -tol)
    }

    #[must_use]
    pub fn maximally_mixed(dim: usize) -> Self {
        let rho = DMatrix::identity(dim, dim) / dim as f64;
        Self { rho }
    }

    #[must_use]
    pub fn classical_projection(&self) -> Vec<f64> {
        (0..self.rho.nrows()).map(|i| self.rho[(i, i)]).collect()
    }

    #[must_use]
    pub fn fidelity_approx(&self, other: &DensityMatrix) -> f64 {
        if self.rho.nrows() != other.rho.nrows() {
            return 0.0;
        }
        self.rho.dot(&other.rho)
    }

    pub fn apply_unitary(&mut self, u: &DMatrix<f64>) {
        if u.nrows() == self.rho.nrows() && u.ncols() == self.rho.ncols() {
            self.rho = u * &self.rho * u.transpose();
        }
    }

    pub fn supertrace(&self, grading: &[Parity]) -> f64 {
        if grading.len() != self.rho.nrows() {
            return 0.0;
        }
        let mut strace = 0.0;
        {
            let mut __iter = (grading.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, p)) => {
                        let val = self.rho[(i, i)];
                        match p {
                            Parity::Even => strace += val,
                            Parity::Odd => strace -= val,
                        }
                    }
                    None => break,
                }
            }
        }
        strace
    }

    #[must_use]
    pub fn graded_tensor_product(
        &self,
        other: &DensityMatrix,
        self_parity: Parity,
        other_parity: Parity,
    ) -> DensityMatrix {
        let (r1, c1) = (self.rho.nrows(), self.rho.ncols());
        let (r2, c2) = (other.rho.nrows(), other.rho.ncols());
        let mut out = DMatrix::zeros(r1 * r2, c1 * c2);

        let mut koszul_sign = 1.0;
        if self_parity == Parity::Odd && other_parity == Parity::Odd {
            koszul_sign = -1.0;
        }

        {
            let mut __iter = (0..r1).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..c1).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let block = &other.rho * (self.rho[(i, j)] * koszul_sign);
                                    out.view_mut((i * r2, j * c2), (r2, c2)).copy_from(&block);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        DensityMatrix { rho: out }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveState {
    dim: usize,
    data: Vec<f64>,
    pub classical_shadow: String,
    pub entropy: f64,
    pub purity: f64,
    #[serde(default)]
    pub grading: Option<Vec<Parity>>,
}

impl CognitiveState {
    pub fn from_density_matrix(
        dm: &DensityMatrix,
        classical_shadow: String,
        grading: Option<Vec<Parity>>,
    ) -> Self {
        let n = dm.dimension();
        let data: Vec<f64> = dm.rho.iter().copied().collect();
        Self {
            dim: n,
            data,
            classical_shadow,
            entropy: dm.von_neumann_entropy(),
            purity: dm.purity(),
            grading,
        }
    }

    pub fn density_matrix(&self) -> DensityMatrix {
        let rho = DMatrix::from_vec(self.dim, self.dim, self.data.clone());
        DensityMatrix { rho }
    }

    pub fn pure(
        state: &[f64],
        classical_shadow: String,
        grading: Option<Vec<Parity>>,
    ) -> Option<Self> {
        let dm = DensityMatrix::from_states(&[state.to_vec()])?;
        Some(Self::from_density_matrix(&dm, classical_shadow, grading))
    }

    pub fn maximally_mixed(dim: usize, grading: Option<Vec<Parity>>) -> Self {
        let dm = DensityMatrix::maximally_mixed(dim);
        Self::from_density_matrix(&dm, "maximally_mixed".into(), grading)
    }

    pub fn is_decohered(&self, threshold: f64) -> bool {
        self.purity < threshold
    }

    pub fn perturb_unitary(&mut self, u: &DMatrix<f64>) {
        let mut dm = self.density_matrix();
        dm.apply_unitary(u);
        self.data = dm.rho.iter().copied().collect();
        self.entropy = dm.von_neumann_entropy();
        self.purity = dm.purity();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_state_entropy() {
        let v1 = vec![1.0, 0.0];
        let v2 = vec![1.0, 0.0];
        let dm = DensityMatrix::from_states(&[v1, v2]).unwrap();

        let s = dm.von_neumann_entropy();
        assert!(s.abs() < 1e-9, "Pure state entropy should be 0, got {}", s);
    }

    #[test]
    fn test_mixed_state_entropy() {
        let v1 = vec![1.0, 0.0];
        let v2 = vec![0.0, 1.0];
        let dm = DensityMatrix::from_states(&[v1, v2]).unwrap();

        let s = dm.von_neumann_entropy();
        assert!(
            (s - std::f64::consts::LN_2).abs() < 1e-5,
            "Orthogonal mix should be ln(2) nats ≈ 0.693, got {}",
            s
        );
        let s_bits = dm.entropy_bits();
        assert!(
            (s_bits - 1.0).abs() < 1e-5,
            "Orthogonal mix should be 1 bit, got {}",
            s_bits
        );
    }

    #[test]
    fn test_fidelity_same_state() {
        let v = vec![1.0, 0.0];
        let dm = DensityMatrix::from_states(&[v]).unwrap();
        let f = dm.fidelity(&dm);
        assert!(
            (f - 1.0).abs() < 1e-6,
            "Fidelity with self should be 1.0, got {}",
            f
        );
    }

    #[test]
    fn test_fidelity_orthogonal_pure() {
        let dm1 = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let dm2 = DensityMatrix::from_states(&[vec![0.0, 1.0]]).unwrap();
        let f = dm1.fidelity(&dm2);
        assert!(
            f.abs() < 1e-6,
            "Fidelity of orthogonal pure states should be 0, got {}",
            f
        );
    }

    #[test]
    fn test_maximally_mixed() {
        let dm = DensityMatrix::maximally_mixed(3);
        let p = dm.purity();
        assert!(
            (p - 1.0 / 3.0).abs() < 1e-6,
            "Purity of I/3 should be 1/3, got {}",
            p
        );
    }

    #[test]
    fn test_classical_projection() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let proj = dm.classical_projection();
        assert!((proj[0] - 1.0).abs() < 1e-10);
        assert!(proj[1].abs() < 1e-10);
    }

    #[test]
    fn test_cognitive_state_roundtrip() {
        let v1 = vec![1.0, 0.0, 0.0];
        let v2 = vec![0.0, 1.0, 0.0];
        let dm = DensityMatrix::from_states(&[v1, v2]).unwrap();
        let cs = CognitiveState::from_density_matrix(&dm, "test".into(), None);
        let dm2 = cs.density_matrix();
        assert!((dm.purity() - dm2.purity()).abs() < 1e-10);
    }

    #[test]
    fn test_cognitive_state_pure() {
        let cs = CognitiveState::pure(&[1.0, 0.0], "pure |0>".into(), None).unwrap();
        assert!((cs.purity - 1.0).abs() < 1e-10);
        assert!(cs.entropy.abs() < 1e-10);
        assert!(!cs.is_decohered(0.5));
    }

    #[test]
    fn test_cognitive_state_decohered() {
        let cs = CognitiveState::maximally_mixed(4, None);
        assert!(cs.is_decohered(0.5));
        assert!(!cs.is_decohered(0.2));
    }

    #[test]
    fn test_fidelity_to_pure() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let f = dm.fidelity_to_pure(&[1.0, 0.0]);
        assert!(
            (f - 1.0).abs() < 1e-10,
            "Fidelity to matching pure state should be 1.0, got {}",
            f
        );
        let f_orth = dm.fidelity_to_pure(&[0.0, 1.0]);
        assert!(
            f_orth.abs() < 1e-10,
            "Fidelity to orthogonal state should be 0.0, got {}",
            f_orth
        );
    }

    #[test]
    fn test_fidelity_approx_bound() {
        let dm1 = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let dm2 = DensityMatrix::from_states(&[vec![0.6, 0.8]]).unwrap();
        let exact = dm1.fidelity(&dm2);
        let approx = dm1.fidelity_approx(&dm2);
        assert!(
            approx <= exact + 1e-10,
            "Approx ({}) should be <= exact ({})",
            approx,
            exact
        );
    }

    #[test]
    fn test_apply_unitary() {
        let mut dm = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let original_purity = dm.purity();

        let h = 1.0 / 2.0f64.sqrt();
        let u = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);
        dm.apply_unitary(&u);

        assert!(
            (dm.purity() - original_purity).abs() < 1e-10,
            "Purity should be preserved after unitary, got {}",
            dm.purity()
        );

        assert!(
            dm.rho[(0, 0)] < 0.9,
            "State should have changed after Hadamard"
        );

        let mut dm2 = DensityMatrix::from_states(&[vec![1.0, 0.0, 0.0]]).unwrap();
        let p_before = dm2.purity();
        let u_wrong = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);
        dm2.apply_unitary(&u_wrong);
        assert!(
            (dm2.purity() - p_before).abs() < 1e-10,
            "Mismatched dimension should be no-op"
        );
    }

    #[test]
    fn test_supertrace() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let grading = vec![Parity::Even, Parity::Odd];
        let strace = dm.supertrace(&grading);
        assert!(
            (strace - 1.0).abs() < 1e-10,
            "Supertrace of |0><0| with [Even, Odd] should be 1.0, got {}",
            strace
        );

        let bad_grading = vec![Parity::Even];
        let strace_bad = dm.supertrace(&bad_grading);
        assert!(
            strace_bad.abs() < 1e-10,
            "Mismatched grading should return 0.0, got {}",
            strace_bad
        );
    }

    #[test]
    fn test_graded_tensor_product() {
        let dm_a = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let dm_b = DensityMatrix::from_states(&[vec![0.0, 1.0]]).unwrap();

        let ee = dm_a.graded_tensor_product(&dm_b, Parity::Even, Parity::Even);
        assert_eq!(ee.rho.nrows(), 4);
        assert!(
            (ee.purity() - 1.0).abs() < 1e-10,
            "Even x Even tensor should be pure"
        );

        let oo = dm_a.graded_tensor_product(&dm_b, Parity::Odd, Parity::Odd);
        assert_eq!(oo.rho.nrows(), 4);
        let no_sign = dm_a.graded_tensor_product(&dm_b, Parity::Even, Parity::Even);
        let mut sign_differs = false;
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        {
                            let mut __iter = (0..4).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        if (oo.rho[(i, j)] - no_sign.rho[(i, j)]).abs() > 1e-10 {
                                            sign_differs = true;
                                            break;
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                        if sign_differs {
                            break;
                        }
                    }
                    None => break,
                }
            }
        }
        assert!(sign_differs, "Odd x Odd should differ from Even x Even");
    }

    #[test]
    fn test_perturb_unitary() {
        let mut cs = CognitiveState::pure(&[1.0, 0.0], "test".into(), None).unwrap();
        let original_purity = cs.purity;

        let h = 1.0 / 2.0f64.sqrt();
        let u = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);
        cs.perturb_unitary(&u);

        assert!(
            (cs.purity - original_purity).abs() < 1e-10,
            "Purity should be preserved after perturb_unitary, got {}",
            cs.purity
        );
    }

    #[test]
    fn test_from_states_mismatch() {
        let result = DensityMatrix::from_states(&[vec![1.0, 0.0], vec![1.0]]);
        assert!(result.is_none(), "Dimension mismatch should return None");
    }

    #[test]
    fn test_entropy_bits_quantum() {
        let dm = DensityMatrix::maximally_mixed(4);
        let nats = dm.von_neumann_entropy();
        let bits = dm.entropy_bits();
        let expected = nats / std::f64::consts::LN_2;
        assert!(
            (bits - expected).abs() < 1e-10,
            "entropy_bits ({}) should equal von_neumann_entropy / LN_2 ({})",
            bits,
            expected
        );
        assert!(
            (bits - 2.0).abs() < 1e-10,
            "Maximally mixed dim=4 should have 2 bits of entropy, got {}",
            bits
        );
    }

    #[test]
    fn test_cognitive_grading() {
        let grading = Some(vec![Parity::Even, Parity::Odd]);
        let cs = CognitiveState::pure(&[1.0, 0.0], "test".into(), grading.clone()).unwrap();
        assert_eq!(
            cs.grading, grading,
            "Grading should be preserved in CognitiveState"
        );

        let cs_mixed = CognitiveState::maximally_mixed(2, Some(vec![Parity::Even, Parity::Odd]));
        assert!(
            cs_mixed.grading.is_some(),
            "Grading should be preserved in maximally_mixed"
        );
        let g = cs_mixed.grading.unwrap();
        assert_eq!(g.len(), 2);
        assert_eq!(g[0], Parity::Even);
        assert_eq!(g[1], Parity::Odd);
    }

    #[test]
    fn test_pure_state_valid() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        assert!(
            dm.is_valid(),
            "Pure state |0> should be a valid density matrix"
        );
        assert!(dm.is_hermitian(), "Pure state should be Hermitian");
        assert!(dm.trace_is_one(), "Pure state should have trace 1");
        assert!(dm.is_positive_semidefinite(), "Pure state should be PSD");
    }

    #[test]
    fn test_mixed_state_valid() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0], vec![0.0, 1.0]]).unwrap();
        assert!(
            dm.is_valid(),
            "Mixed state should be a valid density matrix"
        );
    }

    #[test]
    fn test_purity_bounds() {
        let dm_pure = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        assert!(
            (dm_pure.purity() - 1.0).abs() < 1e-10,
            "Pure state purity should be 1.0, got {}",
            dm_pure.purity()
        );

        let dm_mixed = DensityMatrix::maximally_mixed(2);
        assert!(
            (dm_mixed.purity() - 0.5).abs() < 1e-10,
            "Maximally mixed dim=2 purity should be 0.5, got {}",
            dm_mixed.purity()
        );

        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0], vec![0.0, 1.0]]).unwrap();
        let purity = dm.purity();
        let dim = dm.dimension() as f64;
        assert!(
            purity >= 1.0 / dim - 1e-10 && purity <= 1.0 + 1e-10,
            "Purity {} should be in [1/d, 1] = [{}, 1]",
            purity,
            1.0 / dim
        );
    }

    #[test]
    fn test_entropy_non_negative() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0], vec![0.0, 1.0]]).unwrap();
        assert!(
            dm.entropy_bits() >= -1e-10,
            "Entropy should be non-negative, got {}",
            dm.entropy_bits()
        );

        let dm_pure = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        assert!(
            dm_pure.entropy_bits().abs() < 1e-10,
            "Pure state entropy should be 0, got {}",
            dm_pure.entropy_bits()
        );
    }

    #[test]
    fn test_trace_equals_one() {
        let dm1 = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        assert!(
            (dm1.trace() - 1.0).abs() < 1e-10,
            "Trace should be 1.0, got {}",
            dm1.trace()
        );

        let dm2 = DensityMatrix::maximally_mixed(5);
        assert!(
            (dm2.trace() - 1.0).abs() < 1e-10,
            "Maximally mixed trace should be 1.0, got {}",
            dm2.trace()
        );

        let v = vec![1.0 / 2.0f64.sqrt(), 1.0 / 2.0f64.sqrt()];
        let dm3 = DensityMatrix::from_states(&[v]).unwrap();
        assert!(
            (dm3.trace() - 1.0).abs() < 1e-10,
            "Superposition state trace should be 1.0, got {}",
            dm3.trace()
        );
    }

    #[test]
    fn test_maximally_mixed_valid() {
        {
            let mut __iter = ([2, 3, 4, 5, 10]).into_iter();
            loop {
                match __iter.next() {
                    Some(dim) => {
                        let dm = DensityMatrix::maximally_mixed(dim);
                        assert!(
                            dm.is_valid(),
                            "Maximally mixed state (dim={}) should be valid",
                            dim
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_higher_dimensional_valid() {
        let v1 = vec![1.0, 0.0, 0.0, 0.0];
        let v2 = vec![0.0, 1.0, 0.0, 0.0];
        let v3 = vec![0.0, 0.0, 1.0, 0.0];
        let dm = DensityMatrix::from_states(&[v1, v2, v3]).unwrap();
        assert!(dm.is_valid(), "4D mixed state should be valid");

        assert!(
            (dm.purity() - 1.0 / 3.0).abs() < 1e-10,
            "Equal mixture of 3 orthogonal states should have purity 1/3, got {}",
            dm.purity()
        );
    }

    #[test]
    fn test_non_orthogonal_states_valid() {
        let v1 = vec![1.0, 0.0];
        let v2 = vec![1.0 / 2.0f64.sqrt(), 1.0 / 2.0f64.sqrt()]; // |+> state
        let dm = DensityMatrix::from_states(&[v1, v2]).unwrap();
        assert!(
            dm.is_valid(),
            "Mixture of non-orthogonal states should be valid"
        );
        assert!(
            dm.purity() > 0.5 && dm.purity() < 1.0,
            "Non-orthogonal mixture purity {} should be between 0.5 and 1.0",
            dm.purity()
        );
    }

    #[test]
    fn test_from_states_empty() {
        let result = DensityMatrix::from_states(&[]);
        assert!(result.is_none(), "Empty states should return None");
    }

    #[test]
    fn test_from_states_single_vector() {
        let dm = DensityMatrix::from_states(&[vec![0.6, 0.8]]).unwrap();
        assert!(dm.is_valid(), "Single vector should produce valid state");
        assert!(
            (dm.purity() - 1.0).abs() < 1e-10,
            "Single vector produces pure state, purity should be 1.0"
        );
    }

    #[test]
    fn test_dimension() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0, 0.0]]).unwrap();
        assert_eq!(dm.dimension(), 3);
    }

    #[test]
    fn test_is_hermitian_asymmetric() {
        let mut rho = DMatrix::zeros(2, 2);
        rho[(0, 0)] = 0.5;
        rho[(1, 1)] = 0.5;
        rho[(0, 1)] = 0.3;
        rho[(1, 0)] = -0.3; // Asymmetric!
        let dm = DensityMatrix { rho };
        assert!(
            !dm.is_hermitian(),
            "Asymmetric matrix should fail Hermiticity check"
        );
        assert!(!dm.is_valid(), "Asymmetric matrix should not be valid");
    }

    #[test]
    fn test_trace_is_one_false_case() {
        let rho = DMatrix::identity(2, 2); // trace = 2
        let dm = DensityMatrix { rho };
        assert!(
            !dm.trace_is_one(),
            "Identity matrix (trace=2) should fail trace_is_one"
        );
    }

    #[test]
    fn test_fidelity_dimension_mismatch() {
        let dm1 = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let dm2 = DensityMatrix::from_states(&[vec![1.0, 0.0, 0.0]]).unwrap();
        assert!(
            dm1.fidelity(&dm2).abs() < 1e-10,
            "Dimension mismatch should return 0.0"
        );
    }

    #[test]
    fn test_fidelity_approx_dimension_mismatch() {
        let dm1 = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let dm2 = DensityMatrix::from_states(&[vec![1.0, 0.0, 0.0]]).unwrap();
        assert!(
            dm1.fidelity_approx(&dm2).abs() < 1e-10,
            "Approx fidelity dimension mismatch should return 0.0"
        );
    }

    #[test]
    fn test_fidelity_to_pure_dimension_mismatch() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let f = dm.fidelity_to_pure(&[1.0, 0.0, 0.0]);
        assert!(
            f.abs() < 1e-10,
            "fidelity_to_pure dimension mismatch should return 0.0"
        );
    }

    #[test]
    fn test_fidelity_symmetry() {
        let dm1 = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let dm2 = DensityMatrix::from_states(&[vec![0.6, 0.8]]).unwrap();
        let f12 = dm1.fidelity(&dm2);
        let f21 = dm2.fidelity(&dm1);
        assert!(
            (f12 - f21).abs() < 1e-6,
            "Fidelity should be symmetric: F(a,b)={} vs F(b,a)={}",
            f12,
            f21
        );
    }

    #[test]
    fn test_fidelity_approx_self() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0], vec![0.0, 1.0]]).unwrap();
        let approx_self = dm.fidelity_approx(&dm);
        let purity = dm.purity();
        assert!(
            (approx_self - purity).abs() < 1e-10,
            "fidelity_approx(self) = {} should equal purity = {}",
            approx_self,
            purity
        );
    }

    #[test]
    fn test_supertrace_all_even() {
        let dm = DensityMatrix::maximally_mixed(3);
        let grading = vec![Parity::Even, Parity::Even, Parity::Even];
        let strace = dm.supertrace(&grading);
        let trace = dm.trace();
        assert!(
            (strace - trace).abs() < 1e-10,
            "All-even supertrace should equal trace"
        );
    }

    #[test]
    fn test_supertrace_all_odd() {
        let dm = DensityMatrix::maximally_mixed(2);
        let grading = vec![Parity::Odd, Parity::Odd];
        let strace = dm.supertrace(&grading);
        let trace = dm.trace();
        assert!(
            (strace + trace).abs() < 1e-10,
            "All-odd supertrace should equal -trace"
        );
    }

    #[test]
    fn test_graded_tensor_product_dimension() {
        let dm_a = DensityMatrix::from_states(&[vec![1.0, 0.0, 0.0]]).unwrap();
        let dm_b = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let result = dm_a.graded_tensor_product(&dm_b, Parity::Even, Parity::Even);
        assert_eq!(
            result.dimension(),
            6,
            "Tensor product of dim 3 and dim 2 should be dim 6"
        );
    }

    #[test]
    fn test_cognitive_state_serde_roundtrip() {
        let cs = CognitiveState::pure(&[1.0, 0.0], "test state".into(), None).unwrap();
        let json = serde_json::to_string(&cs).unwrap();
        let deserialized: CognitiveState = serde_json::from_str(&json).unwrap();
        assert!(
            (cs.purity - deserialized.purity).abs() < 1e-10,
            "Purity should survive JSON roundtrip"
        );
        assert!(
            (cs.entropy - deserialized.entropy).abs() < 1e-10,
            "Entropy should survive JSON roundtrip"
        );
        assert_eq!(cs.classical_shadow, deserialized.classical_shadow);
    }

    #[test]
    fn test_cognitive_state_density_matrix_roundtrip_preserves_matrix() {
        let v = vec![0.6, 0.8]; // Non-trivial pure state
        let dm = DensityMatrix::from_states(&[v]).unwrap();
        let cs = CognitiveState::from_density_matrix(&dm, "test".into(), None);
        let dm2 = cs.density_matrix();
        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (dm.rho[(i, j)] - dm2.rho[(i, j)]).abs() < 1e-10,
                                        "Matrix element ({},{}) should survive roundtrip",
                                        i,
                                        j
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_unitary_preserves_entropy() {
        let mut dm = DensityMatrix::from_states(&[vec![1.0, 0.0], vec![0.0, 1.0]]).unwrap();
        let entropy_before = dm.von_neumann_entropy();

        let h = 1.0 / 2.0f64.sqrt();
        let u = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);
        dm.apply_unitary(&u);

        let entropy_after = dm.von_neumann_entropy();
        assert!(
            (entropy_before - entropy_after).abs() < 1e-10,
            "Unitary should preserve entropy: before={}, after={}",
            entropy_before,
            entropy_after
        );
    }

    #[test]
    fn test_classical_projection_sums_to_trace() {
        let dm = DensityMatrix::from_states(&[vec![0.6, 0.8], vec![1.0, 0.0]]).unwrap();
        let proj = dm.classical_projection();
        let proj_sum: f64 = proj.iter().sum();
        assert!(
            (proj_sum - dm.trace()).abs() < 1e-10,
            "Classical projection sum should equal trace"
        );
    }
}
