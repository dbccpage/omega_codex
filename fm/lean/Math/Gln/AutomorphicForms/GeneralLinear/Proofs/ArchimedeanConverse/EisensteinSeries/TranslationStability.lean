import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.Sections
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.TwoLines
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.InfinitePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LineFamily₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (split)
open GeneralLinearForms.Proofs₂.RealGroupAdmissibility (sd_vol)
open GeneralLinearForms.Proofs₂.EisensteinSections (gaugeCondition_const_mul gaugeCondition_congr)
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le)
open GeneralLinearForms.Proofs₂.WeightedL1Norm (matrixSize_continuous)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem gg_comp_mul_right_of_commute (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry) (w : G k n → ℂ) (hw : GG volume (jA A τ) L w) (h : G k n)
    (hc : ∀ x, h * jA A τ x = jA A τ x * h) : GG volume (jA A τ) L fun g => w (g * h) := by
  obtain ⟨⟨r, hr⟩, hF⟩ := hw
  have e : ∀ g x, w (g * jA A τ x * h) = w (g * h * jA A τ x) := fun g x => by rw [mul_assoc, ← hc, ← mul_assoc]
  refine ⟨⟨r, fun g => ?_⟩, fun i k₀ hk a Ψ g => ?_⟩
  · simp only [e]; exact hr (g * h)
  · simp only [e]; exact hF i k₀ hk a Ψ (g * h)

theorem gg_comp_mul_right (hP : WeakEquationPermTranslateInvariance) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry) (w : G k n → ℂ) (hw : GG volume (jA A τ) L w) (a₁ : G k n) :
    GG volume (jA A τ) L fun g => w (g * a₁) := by
  obtain ⟨y, h, rfl, hc⟩ := split A τ a₁
  have h1 := (hP ℝ volume sd_vol n (G k n) (jA A τ) L w hw).2.1 y
  refine gaugeCondition_congr volume _ L (gg_comp_mul_right_of_commute A τ L _ h1 h hc) fun g => ?_
  rw [mul_assoc]

theorem gaugeClass_archConvolution [IsTotallyReal k] [AdeleTopologyProperties k] (hc : St_cmp) (ht : St_ht) (hP : WeakEquationPermTranslateInvariance) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry)
    (ν : Measure (GL (Fin (m + 1)) (EE k))) [SFinite ν] {r : ℕ} {κ : GL (Fin (m + 1)) (EE k) → ℂ} (kd : KDf r ν κ)
    {F : G k (m + 1) → ℂ} {C : ℝ} (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (hw : GG volume (jA A τ) L F) :
    GG volume (jA A τ) L (cvE ν κ F) := by
  obtain ⟨hκ, hN⟩ := kd
  obtain ⟨C0, h0⟩ := hN 0
  have hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤ := by
    have h := h0 1 (by simp)
    have e : ∀ x, ∑ j ∈ Finset.range (0 + 1), (-1 : ℂ) ^ j * (Nat.choose 0 j) * κ (((1 : GL (Fin (m + 1)) (EE k)) ^ j)⁻¹ * x) = κ x := by intro x; simp
    simp only [e] at h
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have nn : ∀ x : GL (Fin (m + 1)) (EE k), 0 ≤ nm x ^ r := fun x => pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) r
  have hV : Integrable (fun x => ‖κ x‖ * nm x ^ r) ν := by
    refine ⟨(hκ.norm.mul (matrixSize_continuous.pow r).measurable).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hfin
    rw [enorm_mul, enorm_norm, Real.enorm_eq_ofReal (nn x)]
  refine hC k A (m + 1) τ L _ ν (fun x g => F (g * jE x) * κ x) (fun x => |C| * 2 ^ r * (‖κ x‖ * nm x ^ r)) r inferInstance (fun x => ⟨?_, ?_⟩)
    (fun g => ?_) (fun x g => ?_) (hV.const_mul _)
  · exact gaugeCondition_congr volume _ L (gaugeCondition_const_mul volume _ L _ (gg_comp_mul_right hP A τ L F hw (jE x)) (κ x)) fun g => mul_comm _ _
  · exact (hF.comp (continuous_mul_const _)).mul continuous_const
  · exact (hF.comp (continuous_const.mul (hc k (m + 1)).cont.2.1)).measurable.mul hκ
  · rw [norm_mul]
    calc _ ≤ |C| * (2 * hh g) ^ r * nm x ^ r * ‖κ x‖ := mul_le_mul_of_nonneg_right (norm_apply_mul_archimedean_le ht hb g x) (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring

theorem gaugeClass_act [IsTotallyReal k] [AdeleTopologyProperties k] (ht : AdelicHeightRules k n) (hP : WeakEquationPermTranslateInvariance) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry)
    (μ : G k n →₀ ℂ) {r : ℕ} {F : G k n → ℂ} {C : ℝ} (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (hw : GG volume (jA A τ) L F) :
    GG volume (jA A τ) L (act μ F) := by
  let _ : MeasurableSpace μ.support := ⊤
  have p : ∀ x : G k n, 0 ≤ hh x := fun x => zero_le_one.trans (ht.one x).1
  have C0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 1)
    exact nonneg_of_mul_nonneg_left this (pow_pos (zero_lt_one.trans_le (ht.one 1).1) r)
  have H := hC k A n τ L μ.support Measure.count (fun y g => μ y.1 * F (g * y.1)) (fun y => ‖μ y.1‖ * (C * hh y.1 ^ r)) r inferInstance
    (fun y => ⟨gaugeCondition_const_mul volume _ L _ (gg_comp_mul_right hP A τ L F hw y.1) _, continuous_const.mul (hF.comp (continuous_mul_const _))⟩)
    (fun g => measurable_from_top) (fun y g => ?_) (Integrable.of_finite)
  · refine gaugeCondition_congr volume _ L H fun g => ?_
    rw [integral_count]
    unfold act Finsupp.sum
    exact (Finset.sum_coe_sort μ.support fun y => μ y * F (g * y)).symm
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb _).trans ?_) (norm_nonneg _)
    rw [mul_assoc, ← mul_pow, mul_comm (hh y.1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p _) ((ht.one g).2.2.2 _) r) C0

end GeneralLinearForms.Proofs₂.LineFamily₂
