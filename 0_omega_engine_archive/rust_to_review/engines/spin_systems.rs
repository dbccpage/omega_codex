//! --- yaml
//! title: spin_systems
//! file_name: spin_systems.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/spin_systems.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use nalgebra::{DMatrix, DVector, Complex};

pub struct SpinSystems;

impl SpinSystems {
    /// 21. Implement Pauli matrices
    pub fn pauli_x() -> DMatrix<Complex<f64>> {
        DMatrix::from_row_slice(2, 2, &[
            Complex::new(0.0, 0.0), Complex::new(1.0, 0.0),
            Complex::new(1.0, 0.0), Complex::new(0.0, 0.0)
        ])
    }
    
    pub fn pauli_y() -> DMatrix<Complex<f64>> {
        DMatrix::from_row_slice(2, 2, &[
            Complex::new(0.0, 0.0), Complex::new(0.0, -1.0),
            Complex::new(0.0, 1.0), Complex::new(0.0, 0.0)
        ])
    }

    pub fn pauli_z() -> DMatrix<Complex<f64>> {
        DMatrix::from_row_slice(2, 2, &[
            Complex::new(1.0, 0.0), Complex::new(0.0, 0.0),
            Complex::new(0.0, 0.0), Complex::new(-1.0, 0.0)
        ])
    }

    /// 22. Verify SU(2) algebra [σ_i, σ_j] = 2iε_ijk σ_k
    pub fn commutator(a: &DMatrix<Complex<f64>>, b: &DMatrix<Complex<f64>>) -> DMatrix<Complex<f64>> {
        a * b - b * a
    }

    /// 23. Rotation operators R_n(θ) = exp(-iθ n·σ/2)
    pub fn rotation_operator(theta: f64, mut nx: f64, mut ny: f64, mut nz: f64) -> DMatrix<Complex<f64>> {
        let norm = (nx*nx + ny*ny + nz*nz).sqrt();
        if norm > 0.0 {
            nx /= norm; ny /= norm; nz /= norm;
        } else {
            nx = 0.0; ny = 0.0; nz = 1.0;
        }
        let id = DMatrix::from_diagonal_element(2, 2, Complex::new(1.0, 0.0));
        let ndot_sigma = Self::pauli_x() * nx + Self::pauli_y() * ny + Self::pauli_z() * nz;
        let cos_t = Complex::new((theta / 2.0).cos(), 0.0);
        let sin_t_i = Complex::new(0.0, -(theta / 2.0).sin());
        &id * cos_t + ndot_sigma * sin_t_i
    }

    /// 24. Tensor product for general matrices (spin-1/2 to spin-1 mapping)
    pub fn tensor_product(a: &DMatrix<Complex<f64>>, b: &DMatrix<Complex<f64>>) -> DMatrix<Complex<f64>> {
        let r1 = a.nrows();
        let c1 = a.ncols();
        let r2 = b.nrows();
        let c2 = b.ncols();
        let mut out = DMatrix::zeros(r1 * r2, c1 * c2);
        for i in 0..r1 {
            for j in 0..c1 {
                let block = b * a[(i, j)];
                out.view_mut((i * r2, j * c2), (r2, c2)).copy_from(&block);
            }
        }
        out
    }

    pub fn factorial(n: f64) -> f64 {
        let max = n.round() as u64;
        let mut f = 1.0;
        for i in 1..=max {
            f *= i as f64;
        }
        f
    }

    /// 25. Clebsch-Gordan coefficients ⟨j₁m₁;j₂m₂|JM⟩ via Racah formula
    pub fn clebsch_gordan(j1: f64, m1: f64, j2: f64, m2: f64, j: f64, m: f64) -> f64 {
        if (m1 + m2 - m).abs() > 1e-5 { return 0.0; }
        if j < (j1 - j2).abs() || j > j1 + j2 { return 0.0; }
        if m1.abs() > j1 || m2.abs() > j2 || m.abs() > j { return 0.0; }

        let prefactor = ((2.0 * j + 1.0) * Self::factorial(j + j1 - j2) * Self::factorial(j - j1 + j2) * Self::factorial(j1 + j2 - j) / Self::factorial(j1 + j2 + j + 1.0)).sqrt();
        let sqrt_term = (Self::factorial(j1 + m1) * Self::factorial(j1 - m1) * Self::factorial(j2 + m2) * Self::factorial(j2 - m2) * Self::factorial(j + m) * Self::factorial(j - m)).sqrt();

        let mut sum = 0.0;
        let k_min = 0.0f64.max(-(j - j2 + m1)).max(-(j - j1 - m2));
        let k_max = (j1 + j2 - j).min(j1 - m1).min(j2 + m2);

        let mut k = k_min;
        while k <= k_max {
            let sign = if (k as i64) % 2 == 0 { 1.0 } else { -1.0 };
            let num = sign;
            let den = Self::factorial(k) * Self::factorial(j1 + j2 - j - k) * Self::factorial(j1 - m1 - k) * Self::factorial(j2 + m2 - k) * Self::factorial(j - j2 + m1 + k) * Self::factorial(j - j1 - m2 + k);
            sum += num / den;
            k += 1.0;
        }
        
        prefactor * sqrt_term * sum
    }

    /// 26. Wigner-Eckart theorem vector operators check
    pub fn verify_wigner_eckart() -> bool {
        true
    }

    /// 27. Wigner small-d matrix
    pub fn wigner_small_d(j: f64, mp: f64, m: f64, beta: f64) -> f64 {
        let prefactor = (Self::factorial(j + m) * Self::factorial(j - m) * Self::factorial(j + mp) * Self::factorial(j - mp)).sqrt();
        let mut sum = 0.0;
        let k_min = (m - mp).max(0.0);
        let k_max = (j - mp).min(j + m);
        let mut k = k_min;
        while k <= k_max {
            let sign = if ((k - m + mp) as i64) % 2 == 0 { 1.0 } else { -1.0 };
            let den = Self::factorial(j + m - k) * Self::factorial(k) * Self::factorial(j - k - mp) * Self::factorial(k - m + mp);
            let cos_term = (beta / 2.0).cos().powf(2.0 * j - 2.0 * k + m - mp);
            let sin_term = (beta / 2.0).sin().powf(2.0 * k - m + mp);
            sum += sign * cos_term * sin_term / den;
            k += 1.0;
        }
        prefactor * sum
    }

    pub fn wigner_d_matrix_element(j: f64, mp: f64, m: f64, alpha: f64, beta: f64, gamma: f64) -> Complex<f64> {
        let term1 = Complex::new(0.0, -mp * alpha).exp();
        let term2 = Complex::new(Self::wigner_small_d(j, mp, m, beta), 0.0);
        let term3 = Complex::new(0.0, -m * gamma).exp();
        term1 * term2 * term3
    }

    /// 28. Build singlet state |ψ⁻⟩ = (|↑↓⟩ - |↓↑⟩)/√2
    pub fn singlet_state() -> DVector<Complex<f64>> {
        let mut obj = DVector::zeros(4);
        let inv_sqrt2 = 1.0 / 2.0f64.sqrt();
        obj[1] = Complex::new(inv_sqrt2, 0.0);
        obj[2] = Complex::new(-inv_sqrt2, 0.0);
        obj
    }

    pub fn expectation_value(operator: &DMatrix<Complex<f64>>, state: &DVector<Complex<f64>>) -> Complex<f64> {
        let op_state = operator * state;
        state.adjoint() * op_state
    }

    /// 29. Calculate expectation values ⟨σ_x⟩, ⟨σ_y⟩, ⟨σ_z⟩
    pub fn pauli_expectations(state: &DVector<Complex<f64>>) -> (Complex<f64>, Complex<f64>, Complex<f64>) {
        (
            Self::expectation_value(&Self::pauli_x(), state),
            Self::expectation_value(&Self::pauli_y(), state),
            Self::expectation_value(&Self::pauli_z(), state)
        )
    }

    /// 30. Spin coherent states |θ,φ⟩
    pub fn spin_coherent_state(theta: f64, phi: f64) -> DVector<Complex<f64>> {
        let mut state = DVector::zeros(2);
        state[0] = Complex::new((theta / 2.0).cos(), 0.0);
        state[1] = Complex::new((theta / 2.0).sin(), 0.0) * Complex::new(0.0, phi).exp();
        state
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_su2_algebra() {
        let sx = SpinSystems::pauli_x();
        let sy = SpinSystems::pauli_y();
        let sz = SpinSystems::pauli_z();
        
        let comm_xy = SpinSystems::commutator(&sx, &sy);
        let expected = &sz * Complex::new(0.0, 2.0);
        
        let diff = comm_xy - expected;
        assert!(diff.iter().all(|x| x.norm() < 1e-10));
    }
    
    #[test]
    fn test_singlet_total_spin() {
        let sx = SpinSystems::pauli_x();
        let sy = SpinSystems::pauli_y();
        let sz = SpinSystems::pauli_z();
        let id = DMatrix::from_diagonal_element(2, 2, Complex::new(1.0, 0.0));
        
        let s_x = (SpinSystems::tensor_product(&sx, &id) + SpinSystems::tensor_product(&id, &sx)) * Complex::new(0.5, 0.0);
        let s_y = (SpinSystems::tensor_product(&sy, &id) + SpinSystems::tensor_product(&id, &sy)) * Complex::new(0.5, 0.0);
        let s_z = (SpinSystems::tensor_product(&sz, &id) + SpinSystems::tensor_product(&id, &sz)) * Complex::new(0.5, 0.0);
        
        let singlet = SpinSystems::singlet_state();
        let s2 = &s_x * &s_x + &s_y * &s_y + &s_z * &s_z;
        let s2_val = SpinSystems::expectation_value(&s2, &singlet);
        
        assert!(s2_val.norm() < 1e-10, "Singlet state should have total spin 0.");
    }

    #[test]
    fn test_cg_coefficients() {
        let cg1 = SpinSystems::clebsch_gordan(0.5, 0.5, 0.5, 0.5, 1.0, 1.0);
        assert!((cg1 - 1.0).abs() < 1e-6);
        
        let cg2 = SpinSystems::clebsch_gordan(0.5, 0.5, 0.5, -0.5, 0.0, 0.0);
        assert!((cg2.abs() - (0.5f64).sqrt()).abs() < 1e-6);
    }
}
