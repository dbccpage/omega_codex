import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrthogonalComplementPartOne
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanParameters

theorem main : SmoothVectors₃.AllRightTranslationProperties → LevelKernelWithSmallSupportExists → LevelConvolutionUniformApproximation := by
  intro _ hK k _ _ _ f M 𝒰 hCS v hv ε hε
  obtain ⟨-, hlev, hcont, -⟩ := hCS.2 v hv
  have h1 : RightTranslationOperator₂ (jE (1 : GL (Fin f.n) (EE k))) v = v := by
    ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂]
  have hU : {x : GL (Fin f.n) (EE k) | ‖RightTranslationOperator₂ (jE x) v - v‖ < ε} ∈ 𝓝 (1 : GL (Fin f.n) (EE k)) := by
    have hc : Continuous fun x : GL (Fin f.n) (EE k) => ‖RightTranslationOperator₂ (jE x) v - v‖ := (hcont.sub continuous_const).norm
    refine (isOpen_lt hc continuous_const).mem_nhds ?_
    show ‖RankinSelbergDefinitions.RightTranslationOperator₂ (jE (1 : GL (Fin f.n) (EE k))) v - v‖ < ε
    rw [h1, sub_self, norm_zero]; exact hε
  obtain ⟨α, hα, hαU⟩ := hK k f.n M _ hU
  have hpt : ∀ y g, α y ≠ 0 → ‖v (g * y) - v g‖ ≤ ε := by
    intro y g hy
    have e1 : v (g * y) = (RightTranslationOperator₂ (jE (glInfiniteComponent y)) v) g := by
      have := hlev _ (g * jE (glInfiniteComponent y)) (hα.fin y hy)
      rw [mul_assoc, mul_inv_cancel_left] at this
      rw [this]; simp [RankinSelbergDefinitions.RightTranslationOperator₂]
    rw [e1]
    exact ((RightTranslationOperator₂ (jE (glInfiniteComponent y)) v - v).norm_coe_le_norm g).trans (hαU y hy).le
  have hIα : Integrable α (Measure.haar : Measure (G k f.n)) := hα.cont.integrable_of_hasCompactSupport hα.cpt
  have hI : 0 < ∫ y, α y ∂(Measure.haar : Measure (G k f.n)) :=
    hα.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hα.cpt hα.pos.2 hα.pos.1.ne'
  refine ⟨α, (∫ y, α y ∂(Measure.haar : Measure (G k f.n)))⁻¹, hα, fun g => ?_⟩
  set I := ∫ y, α y ∂(Measure.haar : Measure (G k f.n)) with hIdef
  have hc1 : Continuous fun y => (α y : ℂ) * v (g * y) :=
    (continuous_ofReal.comp hα.cont).mul (v.continuous.comp (continuous_const.mul continuous_id))
  have hi1 : Integrable (fun y => (α y : ℂ) * v (g * y)) (Measure.haar : Measure (G k f.n)) := by
    refine hc1.integrable_of_hasCompactSupport ?_
    have : HasCompactSupport fun y => (α y : ℂ) := hα.cpt.comp_left (g := fun r : ℝ => (r : ℂ)) ofReal_zero
    exact this.mul_right
  have hi2 : Integrable (fun y => (α y : ℂ) * v g) (Measure.haar : Measure (G k f.n)) := hIα.ofReal.mul_const _
  have e2 : ∫ y, (α y : ℂ) * v g ∂(Measure.haar : Measure (G k f.n)) = (I : ℂ) * v g := by
    rw [integral_mul_const]; congr 1; exact integral_ofReal
  have e3 : ((I⁻¹ : ℝ) : ℂ) * cv α v g - v g = ((I⁻¹ : ℝ) : ℂ) * ∫ y, ((α y : ℂ) * v (g * y) - (α y : ℂ) * v g) ∂(Measure.haar : Measure (G k f.n)) := by
    rw [integral_sub hi1 hi2, e2, mul_sub, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hI.ne', ofReal_one, one_mul]; rfl
  rw [e3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hI)]
  have hb : ‖∫ y, ((α y : ℂ) * v (g * y) - (α y : ℂ) * v g) ∂(Measure.haar : Measure (G k f.n))‖ ≤ ∫ y, α y * ε ∂(Measure.haar : Measure (G k f.n)) := by
    refine norm_integral_le_of_norm_le (hIα.mul_const ε) (Eventually.of_forall fun y => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hα.pos.2 y)]
    by_cases hy : α y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left (hpt y g hy) (hα.pos.2 y)
  rw [integral_mul_const] at hb
  calc I⁻¹ * _ ≤ I⁻¹ * (I * ε) := mul_le_mul_of_nonneg_left hb (inv_pos.2 hI).le
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hI.ne', one_mul]

end GeneralLinearForms.Proofs₂.OrthogonalComplementPartOne
