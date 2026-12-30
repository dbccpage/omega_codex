import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.RootEstimate
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelRapidDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

theorem main : ArchimedeanWhittakerIntegrals.St_hg → ConvolvedWhittakerFunctionBound := by
  intro hg n c r κ W C hc0 hm hK0 hDf hc hW hU
  obtain ⟨ν, h1, -, -, H⟩ := hg ℝ volume inferInstance n
  have hK : Integrable (fun x => κ x * (bn x ^ r : ℝ)) ν := (H _).1.mp hK0
  have hV : cvR W κ = RightConvolution₇ ν W κ := by funext g; exact (H _).2
  rw [hV]
  choose CN hCN using hDf
  have hD : ∀ N (y : GL (Fin n) ℝ), (∀ i j, ‖(y.val - 1) i j‖ ≤ 1 / (2 * n)) → Integrable (fun x => IteratedDifference₄ κ N y x * (bn x ^ r : ℝ)) ν ∧
      ∫ x, ‖IteratedDifference₄ κ N y x‖ * bn x ^ r ∂ν ≤ CN N * (∑ i, ∑ j, ‖(y.val - 1) i j‖) ^ N := fun N y hy => by
    obtain ⟨a1, a2⟩ := hCN N y hy
    refine ⟨(H _).1.mp a1, ?_⟩
    rw [(H _).2, integral_complex_ofReal] at a2
    rw [Complex.norm_real, Real.norm_eq_abs] at a2
    exact (le_abs_self _).trans a2
  set I0 := ∫ x, ‖κ x‖ * bn x ^ r ∂ν with hI0
  have hI : 0 ≤ I0 := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (le_trans zero_le_one (groupNorm_ge_one _)) _)
  have hC := C_nn hW
  set K : ℝ := (1 + 2 * (n : ℝ) ^ 2) ^ 2 with hKd
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 1 + 2 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    exact one_le_pow₀ this
  set A : ℝ := 2 + (n : ℝ) ^ 2 * K ^ 2 / |c| with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (n : ℝ) ^ 2 * K ^ 2 / |c| := by positivity
    linarith
  set L : ℝ := (1 + 2 * n) * K with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨V_cont ν hc hW hm hK, fun y g hy => V_eq ν hU y g hy, r,
    fun N => C * L ^ r * (|CN (N * n)| + I0) * A ^ (N * n), fun N => r + 2 * (N * n), ?_⟩
  intro g C' hC' hgB N y t o hy ho
  show ‖RightConvolution₇ ν W κ (y * dg t * o * g)‖ * _ ≤ _
  have e0 : y * dg t * o * g = y * (dg t * (o * g)) := by simp only [mul_assoc]
  have hek : ∀ x : ℝ, ‖ek x‖ = 1 := fun x => by
    unfold ek
    have : (2 * (Real.pi : ℂ) * I * (dd ℝ : ℂ) * ((RCLike.re x : ℝ) : ℂ)) = ((2 * Real.pi * dd ℝ * RCLike.re x : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [e0, V_eq ν hU y _ hy, norm_mul, hek, one_mul]
  set h := o * g with hh
  have hbh : bn h ≤ K * C' := by
    have b1 := bn_le_of_Bn (unitary_Bn ho)
    have b2 := bn_le_of_Bn hgB
    have b3 : 1 + 2 * (n : ℝ) ^ 2 * C' ≤ (1 + 2 * (n : ℝ) ^ 2) * C' := by nlinarith [sq_nonneg (n : ℝ)]
    have b0 : 0 ≤ bn g := le_trans zero_le_one (groupNorm_ge_one _)
    calc bn h ≤ bn o * bn g := bn_mul_le_mul_bn o g
      _ ≤ (1 + 2 * (n : ℝ) ^ 2 * 1) * ((1 + 2 * (n : ℝ) ^ 2) * C') :=
          mul_le_mul b1 (b2.trans b3) b0 (by positivity)
      _ = K * C' := by rw [hKd]; ring
  have hhB : HasEntriesBoundedBy (K * C') h := fun a b => ⟨((Bn_bn_self h) a b).1.trans hbh, ((Bn_bn_self h) a b).2.trans hbh⟩
  have hht := one_le_height₅ t
  have hbp : bn (dg t * h) ^ r ≤ L ^ r * C' ^ r * hgt t ^ r := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (le_trans zero_le_one (groupNorm_ge_one _)) ?_ r
    calc bn (dg t * h) ≤ bn (dg t) * bn h := bn_mul_le_mul_bn _ _
      _ ≤ ((1 + 2 * n) * hgt t) * (K * C') := mul_le_mul (norm_diagonal_le_height t) hbh (le_trans zero_le_one (groupNorm_ge_one _)) (by positivity)
      _ = L * C' * hgt t := by rw [hL]; ring
  have hAA : 2 + (n : ℝ) ^ 2 * (K * C') ^ 2 / |c| ≤ A * C' ^ 2 := by
    have hq : 0 ≤ (n : ℝ) ^ 2 * K ^ 2 / |c| := by positivity
    have e : (n : ℝ) ^ 2 * (K * C') ^ 2 / |c| = (n : ℝ) ^ 2 * K ^ 2 / |c| * C' ^ 2 := by ring
    have : (1 : ℝ) ≤ C' ^ 2 := one_le_pow₀ hC'
    rw [e, hA]; nlinarith
  set R : ℝ := C * L ^ r * (|CN (N * n)| + I0) * A ^ (N * n) * C' ^ (r + 2 * (N * n)) * hgt t ^ r with hR
  have hsum : 0 ≤ |CN (N * n)| + I0 := by linarith [abs_nonneg (CN (N * n))]
  have hgen : ∀ X : ℝ, 0 ≤ X → X ≤ (A * C' ^ 2) ^ (N * n) →
      C * bn (dg t * h) ^ r * (|CN (N * n)| + I0) * X ≤ R := fun X hX0 hX => by
    calc C * bn (dg t * h) ^ r * (|CN (N * n)| + I0) * X
        ≤ C * (L ^ r * C' ^ r * hgt t ^ r) * (|CN (N * n)| + I0) * (A * C' ^ 2) ^ (N * n) := by
          refine mul_le_mul ?_ hX hX0 (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbp hC) hsum
      _ = R := by rw [hR, mul_pow, ← pow_mul, pow_add]; ring
  have hone : (1 : ℝ) ≤ (A * C' ^ 2) ^ (N * n) := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hC'))
  apply prod_le _ R _ _ (norm_nonneg _)
  · have ha := (integrable_and_norm_integral_mul_kernel_le ν hc hW hm hK (dg t * h)).2
    have hP : 0 ≤ C * bn (dg t * h) ^ r := mul_nonneg hC (pow_nonneg (le_trans zero_le_one (groupNorm_ge_one _)) _)
    refine (ha.trans ?_).trans (hgen 1 zero_le_one hone)
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (CN (N * n))]) hP
  · intro i
    split_ifs with hi
    · rw [← pow_mul]
      refine (key ν hc0 hc hW hm hK hU (N * n) (CN (N * n)) (hD (N * n)) t h (K * C') hhB i hi).trans ?_
      have hq : 0 ≤ (n : ℝ) ^ 2 * (K * C') ^ 2 / |c| := by positivity
      exact hgen _ (by positivity) (pow_le_pow_left₀ (by positivity) hAA _)
    · rw [one_pow, mul_one]
      have ha := (integrable_and_norm_integral_mul_kernel_le ν hc hW hm hK (dg t * h)).2
      have hP : 0 ≤ C * bn (dg t * h) ^ r := mul_nonneg hC (pow_nonneg (le_trans zero_le_one (groupNorm_ge_one _)) _)
      refine (ha.trans ?_).trans (hgen 1 zero_le_one hone)
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (CN (N * n))]) hP
  · intro i
    split_ifs
    · exact one_le_pow₀ (by linarith [norm_nonneg (rt t i).val])
    · exact le_refl _

end GeneralLinearForms.Proofs₂.KernelRapidDecay
