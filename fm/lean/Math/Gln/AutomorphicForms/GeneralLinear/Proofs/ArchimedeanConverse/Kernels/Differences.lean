import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.HeightBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelRapidDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

section
variable (ν : Measure (GL (Fin n) ℝ)) {W : GL (Fin n) ℝ → ℂ} {C : ℝ} {r : ℕ}

lemma C_nn (hW : ∀ x, ‖W x‖ ≤ C * bn x ^ r) : 0 ≤ C := by
  have h := (norm_nonneg _).trans (hW 1)
  have hb : 0 < bn (1 : GL (Fin n) ℝ) ^ r := pow_pos (lt_of_lt_of_le zero_lt_one (groupNorm_ge_one _)) _
  exact nonneg_of_mul_nonneg_left h hb

lemma norm_translate_mul_kernel_le (hW : ∀ x, ‖W x‖ ≤ C * bn x ^ r) (K : GL (Fin n) ℝ → ℂ) (p x : GL (Fin n) ℝ) :
    ‖W (p * x) * K x‖ ≤ C * bn p ^ r * (‖K x‖ * bn x ^ r) := by
  have hC := C_nn hW
  have h0 : 0 ≤ bn (p * x) := le_trans zero_le_one (groupNorm_ge_one _)
  have h1 : bn (p * x) ^ r ≤ bn p ^ r * bn x ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 (bn_mul_le_mul_bn p x) r
  rw [norm_mul]
  calc ‖W (p * x)‖ * ‖K x‖ ≤ (C * (bn p ^ r * bn x ^ r)) * ‖K x‖ :=
        mul_le_mul_of_nonneg_right ((hW _).trans (mul_le_mul_of_nonneg_left h1 hC)) (norm_nonneg _)
    _ = _ := by ring

lemma nrm_int {K : GL (Fin n) ℝ → ℂ} (hK : Integrable (fun x => K x * (bn x ^ r : ℝ)) ν) :
    Integrable (fun x => ‖K x‖ * bn x ^ r) ν := by
  refine hK.norm.congr (Eventually.of_forall fun x => ?_)
  have : 0 ≤ bn x ^ r := pow_nonneg (le_trans zero_le_one (groupNorm_ge_one _)) _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]

lemma integrable_and_norm_integral_mul_kernel_le (hc : Continuous W) (hW : ∀ x, ‖W x‖ ≤ C * bn x ^ r) {K : GL (Fin n) ℝ → ℂ} (hm : Measurable K)
    (hK : Integrable (fun x => K x * (bn x ^ r : ℝ)) ν) (p : GL (Fin n) ℝ) :
    Integrable (fun x => W (p * x) * K x) ν ∧ ‖∫ x, W (p * x) * K x ∂ν‖ ≤ C * bn p ^ r * ∫ x, ‖K x‖ * bn x ^ r ∂ν := by
  have hi := (nrm_int ν hK).const_mul (C * bn p ^ r)
  have hme : AEStronglyMeasurable (fun x => W (p * x) * K x) ν :=
    (((hc.comp (continuous_const.mul continuous_id)).measurable).mul hm).aestronglyMeasurable
  refine ⟨hi.mono' hme (Eventually.of_forall fun x => norm_translate_mul_kernel_le hW K p x), ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => norm_translate_mul_kernel_le hW K p x)

lemma fc : FirstCountableTopology (GL (Fin n) ℝ) := by
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  exact (Units.isEmbedding_embedProduct (M := Matrix (Fin n) (Fin n) ℝ)).isInducing.firstCountableTopology

lemma V_cont (hc : Continuous W) (hW : ∀ x, ‖W x‖ ≤ C * bn x ^ r) {K : GL (Fin n) ℝ → ℂ} (hm : Measurable K)
    (hK : Integrable (fun x => K x * (bn x ^ r : ℝ)) ν) : Continuous fun p => ∫ x, W (p * x) * K x ∂ν := by
  rw [continuous_iff_continuousAt]
  intro p0
  have := fc (n := n)
  have hC := C_nn hW
  have hi := (nrm_int ν hK).const_mul (C * (bn p0 + 1) ^ r)
  refine continuousAt_of_dominated (bound := fun x => C * (bn p0 + 1) ^ r * (‖K x‖ * bn x ^ r)) ?_ ?_ hi ?_
  · exact Eventually.of_forall fun p =>
      (((hc.comp (continuous_const.mul continuous_id)).measurable).mul hm).aestronglyMeasurable
  · have hev : ∀ᶠ p in 𝓝 p0, bn p < bn p0 + 1 :=
      (groupNorm_continuous (𝕜 := ℝ) (n := n)).continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with p hp
    refine Eventually.of_forall fun x => (norm_translate_mul_kernel_le hW K p x).trans ?_
    have hb : 0 ≤ bn p := le_trans zero_le_one (groupNorm_ge_one _)
    have hx : 0 ≤ ‖K x‖ * bn x ^ r := mul_nonneg (norm_nonneg _) (pow_nonneg (le_trans zero_le_one (groupNorm_ge_one _)) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hp.le r) hC) hx
  · exact Eventually.of_forall fun x =>
      ((hc.comp (continuous_id.mul continuous_const)).mul continuous_const).continuousAt

def IteratedDifference₄ (κ : GL (Fin n) ℝ → ℂ) (N : ℕ) (Y x : GL (Fin n) ℝ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((Y ^ j)⁻¹ * x)

lemma Df_meas {κ : GL (Fin n) ℝ → ℂ} (hm : Measurable κ) (N : ℕ) (Y : GL (Fin n) ℝ) : Measurable (IteratedDifference₄ κ N Y) := by
  unfold IteratedDifference₄
  exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hm.comp (measurable_const_mul _))

lemma diff_id [ν.IsMulLeftInvariant] (hc : Continuous W) (hW : ∀ x, ‖W x‖ ≤ C * bn x ^ r) {κ : GL (Fin n) ℝ → ℂ} (hm : Measurable κ)
    (hK : Integrable (fun x => κ x * (bn x ^ r : ℝ)) ν) (N : ℕ) (p Y : GL (Fin n) ℝ) (z : ℂ)
    (hz : ∀ j : ℕ, ∫ x, W (p * Y ^ j * x) * κ x ∂ν = z ^ j * ∫ x, W (p * x) * κ x ∂ν) :
    ∫ x, W (p * x) * IteratedDifference₄ κ N Y x ∂ν = (1 - z) ^ N * ∫ x, W (p * x) * κ x ∂ν := by
  have hint : ∀ j : ℕ, Integrable (fun x => W (p * x) * κ ((Y ^ j)⁻¹ * x)) ν := fun j => by
    have := ((integrable_and_norm_integral_mul_kernel_le ν hc hW hm hK (p * Y ^ j)).1).comp_mul_left (Y ^ j)⁻¹
    simpa [mul_assoc] using this
  have hval : ∀ j : ℕ, ∫ x, W (p * x) * κ ((Y ^ j)⁻¹ * x) ∂ν = z ^ j * ∫ x, W (p * x) * κ x ∂ν := fun j => by
    rw [← hz j, ← integral_mul_left_eq_self (fun x => W (p * x) * κ ((Y ^ j)⁻¹ * x)) (Y ^ j)]
    simp [mul_assoc]
  have e : ∀ x, W (p * x) * IteratedDifference₄ κ N Y x = ∑ j ∈ Finset.range (N + 1), ((-1 : ℂ) ^ j * N.choose j) * (W (p * x) * κ ((Y ^ j)⁻¹ * x)) := fun x => by
    unfold IteratedDifference₄; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => (hint j).const_mul _]
  simp only [integral_const_mul, hval]
  have hb : (1 - z) ^ N = ∑ j ∈ Finset.range (N + 1), (-z) ^ j * 1 ^ (N - j) * N.choose j := by
    rw [← add_pow]; ring
  rw [hb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow z j]; ring
end

end GeneralLinearForms.Proofs₂.KernelRapidDecay
