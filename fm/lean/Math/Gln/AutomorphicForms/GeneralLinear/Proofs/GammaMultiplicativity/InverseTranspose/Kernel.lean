import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InverseTranspose.KernelDifferences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelInverseTranspose
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.AdelicGLUnimodular (invTranspose_involutive_apply invTranspose_map_mul continuous_invTranspose₅ tE)
open GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces (map_transposeInv_eq transposeInv_one_eq)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem arA {C L d t K2 : ℝ} (N : ℕ) (k0 : 0 ≤ K2) (L0 : 0 ≤ L) (d0 : 0 ≤ d) (t0 : 0 ≤ t) (h : t ≤ L * d) :
    C * t ^ N ≤ (|C| * L ^ N + K2 * (2 * L) ^ N) * d ^ N := by
  have q1 : t ^ N ≤ (L * d) ^ N := pow_le_pow_left₀ t0 h N
  have q2 : C * t ^ N ≤ |C| * (L * d) ^ N := mul_le_mul (le_abs_self C) q1 (pow_nonneg t0 N) (abs_nonneg C)
  rw [mul_pow] at q2
  have p2 : 0 ≤ K2 * (2 * L) ^ N * d ^ N := mul_nonneg (mul_nonneg k0 (pow_nonneg (by linarith) N)) (pow_nonneg d0 N)
  linarith

theorem arB {C L d t K2 : ℝ} (N : ℕ) (k0 : 0 ≤ K2) (L0 : 0 ≤ L) (d0 : 0 ≤ d) (t0 : 1 / 2 < t) (h : t ≤ L * d) :
    K2 ≤ (|C| * L ^ N + K2 * (2 * L) ^ N) * d ^ N := by
  have q2 : 1 ≤ (2 * L * d) ^ N := one_le_pow₀ (by linarith)
  rw [mul_pow] at q2
  have p1 : 0 ≤ |C| * L ^ N * d ^ N := mul_nonneg (mul_nonneg (abs_nonneg C) (pow_nonneg L0 N)) (pow_nonneg d0 N)
  have := mul_le_mul_of_nonneg_left q2 k0
  linarith

theorem kernel_condition_comp_inverseTranspose (r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] {κ : GL (Fin n) (EE k) → ℂ} (hK : KDf r ν κ) : KDf r ν (κ ∘ transposeInverse₃) := by
  refine ⟨hK.1.comp continuous_invTranspose₅.measurable, fun N => ?_⟩
  obtain ⟨C, hC⟩ := hK.2 N
  obtain ⟨C0, hC0⟩ := hK.2 0
  have hI : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν ≤ ENNReal.ofReal |C0| := by
    have := hC0 1 (by simp)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, inv_one, one_mul] at this
    exact this.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := ⟨_, rfl⟩
  have b0 : 0 ≤ b := hb ▸ norm_nonneg _
  have c0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have L0 : (0 : ℝ) ≤ n * (2 * b) := mul_nonneg c0 (by linarith)
  have P0 : (0 : ℝ) ≤ n * (b + 1 / 2 + 2 * b) := mul_nonneg c0 (by linarith)
  obtain ⟨K2, k0, hK2⟩ := exists_kernel_bound_on_bounded hK.1 r ν N (abs_nonneg C0) hI P0
  refine ⟨(n : ℝ) ^ r * (|C| * (n * (2 * b)) ^ N + K2 * (2 * (n * (2 * b))) ^ N), fun y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := half hy
  rw [← hb] at h1 h2 h3
  have d0 : 0 ≤ ‖y.val - 1‖ := norm_nonneg _
  have e1 : ‖(transposeInverse₃ y).val - 1‖ ≤ n * (2 * b) * ‖y.val - 1‖ := by
    have : (transposeInverse₃ y).val - 1 = (y.inv - 1)ᵀ := by
      show y.invᵀ - 1 = _
      rw [transpose_sub, transpose_one]
    rw [this, mul_assoc]
    exact (tr_le _).trans (mul_le_mul_of_nonneg_left h3 c0)
  have e2 : nm (transposeInverse₃ y) ≤ n * (b + 1 / 2 + 2 * b) :=
    (matrixSize_inverseTranspose_le y).trans (mul_le_mul_of_nonneg_left (add_le_add h2 h1) c0)
  have key : J κ r ν N (transposeInverse₃ y) ≤ ENNReal.ofReal ((|C| * (n * (2 * b)) ^ N + K2 * (2 * (n * (2 * b))) ^ N) * ‖y.val - 1‖ ^ N) := by
    by_cases hh : ‖(transposeInverse₃ y).val - 1‖ ≤ 1 / 2
    · exact (hC (transposeInverse₃ y) hh).trans (ENNReal.ofReal_le_ofReal (arA N k0 L0 d0 (norm_nonneg _) e1))
    · exact (hK2 (transposeInverse₃ y) e2).trans (ENNReal.ofReal_le_ofReal (arB N k0 L0 d0 (not_le.1 hh) e1))
  refine (red κ r ν N y).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (pow_nonneg c0 r)]
  exact mul_le_mul_right key _

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → ReductionTheory.St_mat → EisensteinSums.ArchimedeanHaarUnimodular → GeneralLinearForms.GammaMultiplicativity.SmoothingKernelTransposeInverse := by
  intro hc _ _ _ k _ _ _ n r ν _ κ hK
  exact ⟨kernel_condition_comp_inverseTranspose r ν hK, fun F => cv hc ν κ F⟩

end GeneralLinearForms.Proofs₂.KernelInverseTranspose
