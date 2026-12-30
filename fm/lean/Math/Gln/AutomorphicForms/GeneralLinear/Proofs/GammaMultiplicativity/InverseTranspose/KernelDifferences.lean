import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InverseTranspose.MeasureAndConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelInverseTranspose
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.AdelicGLUnimodular (invTranspose_involutive_apply invTranspose_map_mul continuous_invTranspose₅ tE)
open GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces (map_transposeInv_eq transposeInv_one_eq)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def IteratedKernelDifference (κ : GL (Fin n) (EE k) → ℂ) (N : ℕ) (y x : GL (Fin n) (EE k)) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)

def J (κ : GL (Fin n) (EE k) → ℂ) (r : ℕ) (ν : Measure (GL (Fin n) (EE k))) (N : ℕ) (y : GL (Fin n) (EE k)) : ℝ≥0∞ :=
  ∫⁻ x, ‖IteratedKernelDifference κ N y x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν

theorem Dn_t (κ : GL (Fin n) (EE k) → ℂ) (N : ℕ) (y x : GL (Fin n) (EE k)) : IteratedKernelDifference (κ ∘ transposeInverse₃) N y x = IteratedKernelDifference κ N (transposeInverse₃ y) (transposeInverse₃ x) := by
  unfold IteratedKernelDifference
  refine Finset.sum_congr rfl fun j _ => ?_
  have : transposeInverse₃ ((y ^ j)⁻¹ * x) = ((transposeInverse₃ y) ^ j)⁻¹ * transposeInverse₃ x := by
    show (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k)) ((y ^ j)⁻¹ * x) = ((tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k)) y ^ j)⁻¹ * (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k)) x
    rw [map_mul, map_inv, map_pow]
  rw [Function.comp_apply, this]

theorem w_mul (r : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b * c) :
    ENNReal.ofReal (a ^ r) ≤ ENNReal.ofReal (b ^ r) * ENNReal.ofReal (c ^ r) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg hb r), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha h r)

theorem red (κ : GL (Fin n) (EE k) → ℂ) (r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (N : ℕ) (y : GL (Fin n) (EE k)) :
    J (κ ∘ transposeInverse₃) r ν N y ≤ ENNReal.ofReal ((n : ℝ) ^ r) * J κ r ν N (transposeInverse₃ y) := by
  unfold J
  have e : ∀ x, ‖IteratedKernelDifference (κ ∘ transposeInverse₃) N y x‖ₑ * ENNReal.ofReal (nm x ^ r) =
      (fun x' => ‖IteratedKernelDifference κ N (transposeInverse₃ y) x'‖ₑ * ENNReal.ofReal (nm (transposeInverse₃ x') ^ r)) (transposeInverse₃ x) := fun x => by
    show _ = ‖IteratedKernelDifference κ N (transposeInverse₃ y) (transposeInverse₃ x)‖ₑ * ENNReal.ofReal (nm (transposeInverse₃ (transposeInverse₃ x)) ^ r)
    rw [Dn_t, invTranspose_involutive_apply]
  rw [lintegral_congr e, lint_t ν (fun x' => ‖IteratedKernelDifference κ N (transposeInverse₃ y) x'‖ₑ * ENNReal.ofReal (nm (transposeInverse₃ x') ^ r)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  show ‖IteratedKernelDifference κ N (transposeInverse₃ y) x‖ₑ * ENNReal.ofReal (nm (transposeInverse₃ x) ^ r) ≤ ENNReal.ofReal ((n : ℝ) ^ r) * (‖IteratedKernelDifference κ N (transposeInverse₃ y) x‖ₑ * ENNReal.ofReal (nm x ^ r))
  rw [mul_left_comm]
  exact mul_le_mul_right (w_mul r (matrixSize_nonneg₃ _) (Nat.cast_nonneg n) (matrixSize_inverseTranspose_le x)) _

theorem shift (κ : GL (Fin n) (EE k) → ℂ) (r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (h : GL (Fin n) (EE k)) :
    ∫⁻ x, ‖κ (h⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν ≤ ENNReal.ofReal (nm h ^ r) * ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν := by
  rw [← lintegral_mul_left_eq_self (fun x => ‖κ (h⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r)) h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  show ‖κ (h⁻¹ * (h * x))‖ₑ * ENNReal.ofReal (nm (h * x) ^ r) ≤ ENNReal.ofReal (nm h ^ r) * (‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r))
  rw [inv_mul_cancel_left, mul_left_comm]
  exact mul_le_mul_right (w_mul r (matrixSize_nonneg₃ _) (matrixSize_nonneg₃ _) (matrixSize_mul_le₃ h x)) _

theorem exists_kernel_bound_on_bounded {κ : GL (Fin n) (EE k) → ℂ} (mκ : Measurable κ) (r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (N : ℕ) {C0 : ℝ} (h0 : 0 ≤ C0)
    (hI : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν ≤ ENNReal.ofReal C0) {P : ℝ} (hP : 0 ≤ P) :
    ∃ K2 : ℝ, 0 ≤ K2 ∧ ∀ y : GL (Fin n) (EE k), nm y ≤ P → J κ r ν N y ≤ ENNReal.ofReal K2 := by
  refine ⟨∑ j ∈ Finset.range (N + 1), ‖(-1 : ℂ) ^ j * N.choose j‖ * ((nm (1 : GL (Fin n) (EE k)) * P ^ j) ^ r * C0), ?_, fun y hy => ?_⟩
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (mul_nonneg (matrixSize_nonneg₃ _) (pow_nonneg hP j)) r) h0)
  · have t0 : ∀ j ∈ Finset.range (N + 1), 0 ≤ ‖(-1 : ℂ) ^ j * N.choose j‖ * ((nm (1 : GL (Fin n) (EE k)) * P ^ j) ^ r * C0) := fun j _ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (mul_nonneg (matrixSize_nonneg₃ _) (pow_nonneg hP j)) r) h0)
    rw [ENNReal.ofReal_sum_of_nonneg t0]
    have s1 : J κ r ν N y ≤ ∫⁻ x, ∑ j ∈ Finset.range (N + 1), ‖(-1 : ℂ) ^ j * N.choose j‖ₑ * (‖κ ((y ^ j)⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r)) ∂ν := by
      refine lintegral_mono fun x => ?_
      show ‖IteratedKernelDifference κ N y x‖ₑ * ENNReal.ofReal (nm x ^ r) ≤ ∑ j ∈ Finset.range (N + 1), ‖(-1 : ℂ) ^ j * N.choose j‖ₑ * (‖κ ((y ^ j)⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r))
      simp only [← mul_assoc, ← Finset.sum_mul, ← enorm_mul]
      exact mul_le_mul_left (enorm_sum_le _ _) _
    refine s1.trans ?_
    have mm : ∀ j ∈ Finset.range (N + 1), Measurable fun x : GL (Fin n) (EE k) =>
        ‖(-1 : ℂ) ^ j * N.choose j‖ₑ * (‖κ ((y ^ j)⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r)) := fun j _ =>
      ((mκ.comp (measurable_const_mul _)).enorm.mul (measurable_nm.pow_const r).ennreal_ofReal).const_mul _
    rw [lintegral_finsetSum _ mm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_const_mul' _ _ enorm_ne_top, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    refine mul_le_mul_right ((shift κ r ν (y ^ j)).trans ?_) _
    rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (matrixSize_nonneg₃ _) (pow_nonneg hP j)) r)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (matrixSize_nonneg₃ _) ((matrixSize_pow_le y j).trans ?_) r)) hI
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matrixSize_nonneg₃ _) hy j) (matrixSize_nonneg₃ _)

end GeneralLinearForms.Proofs₂.KernelInverseTranspose
