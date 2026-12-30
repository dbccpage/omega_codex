import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanKernel.IntegrationFunctional

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

lemma bump (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : GL (Fin (m + 1)) (EE k) → ℝ, Continuous v ∧ HasCompactSupport v ∧ (∀ x, 0 ≤ v x) ∧
      (∀ x, v x ≠ 0 → ‖x.val - 1‖ ≤ δ) ∧ ∫ x, v x ∂ν = 1 := by
  have : LocallyCompactSpace (GL (Fin (m + 1)) (EE k)) := Units.isOpenEmbedding_val.locallyCompactSpace
  obtain ⟨f, hc, h0, h1⟩ := exists_continuous_nonneg_pos (1 : GL (Fin (m + 1)) (EE k))
  let v0 : GL (Fin (m + 1)) (EE k) → ℝ := fun x => f x * max 0 (δ - ‖x.val - 1‖)
  have c0 : Continuous v0 := f.continuous.mul (continuous_const.max
    (continuous_const.sub (continuous_norm.comp (Units.continuous_val.sub continuous_const))))
  have s0 : HasCompactSupport v0 := hc.mul_right
  have n0 : ∀ x, 0 ≤ v0 x := fun x => mul_nonneg (h0 x) (le_max_left _ _)
  have p0 : v0 1 ≠ 0 := by
    simp only [v0, Units.val_one, sub_self, norm_zero, sub_zero]
    rw [max_eq_right hδ.le]
    exact mul_ne_zero h1 hδ.ne'
  have hI : 0 < ∫ x, v0 x ∂ν := c0.integral_pos_of_hasCompactSupport_nonneg_nonzero s0 n0 p0
  refine ⟨fun x => (∫ x, v0 x ∂ν)⁻¹ * v0 x, continuous_const.mul c0, s0.mul_left,
    fun x => mul_nonneg (inv_nonneg.2 hI.le) (n0 x), fun x hx => ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    apply hx
    simp only [v0]
    rw [max_eq_left (by linarith)]; simp
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

def pp (ε : ℝ) (x : GL (Fin (m + 1)) (EE k)) : ℝ := if ‖x.val - 1‖ ≤ ε then 1 else 2

lemma ball_meas (ε : ℝ) : MeasurableSet {x : GL (Fin (m + 1)) (EE k) | ‖x.val - 1‖ ≤ ε} := by
  have h : IsClosed {x : GL (Fin (m + 1)) (EE k) | ‖x.val - 1‖ ≤ ε} :=
    isClosed_le (continuous_norm.comp (Units.continuous_val.sub continuous_const)) continuous_const
  exact h.measurableSet

lemma measurable_pp (ε : ℝ) : Measurable (pp ε : GL (Fin (m + 1)) (EE k) → ℝ) :=
  Measurable.ite (ball_meas ε) measurable_const measurable_const

lemma one_le_pp (ε : ℝ) (x : GL (Fin (m + 1)) (EE k)) : 1 ≤ pp ε x := by unfold pp; split_ifs <;> norm_num
lemma cutoffProfile_le_two (ε : ℝ) (x : GL (Fin (m + 1)) (EE k)) : pp ε x ≤ 2 := by unfold pp; split_ifs <;> norm_num

lemma pos_ae {ν : Measure (GL (Fin (m + 1)) (EE k))} {ε : ℝ} {w : GL (Fin (m + 1)) (EE k) → ℂ}
    (hw : Integrable w ν) (h1 : ∫ x, w x ∂ν = 1) (h2 : ∫ x, pp ε x * ‖w x‖ ∂ν ≤ 1) :
    ∀ᵐ x ∂ν, w x = ((if ‖x.val - 1‖ ≤ ε then ‖w x‖ else 0 : ℝ) : ℂ) := by
  have ip : Integrable (fun x => pp ε x * ‖w x‖) ν := by
    refine (hw.norm.const_mul 2).mono' ((measurable_pp ε).aestronglyMeasurable.mul hw.norm.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg (by have := one_le_pp ε x; linarith)]
    exact mul_le_mul_of_nonneg_right (cutoffProfile_le_two ε x) (norm_nonneg _)
  have ir : Integrable (fun x => (w x).re) ν := hw.re
  have er : ∫ x, (w x).re ∂ν = 1 := by
    have := Complex.reCLM.integral_comp_comm hw
    simp only [Complex.reCLM_apply] at this
    rw [this, h1]; simp
  have hn : ∀ x, 0 ≤ pp ε x * ‖w x‖ - (w x).re := fun x => by
    have a := Complex.re_le_norm (w x)
    have b := mul_le_mul_of_nonneg_right (one_le_pp ε x) (norm_nonneg (w x))
    linarith
  have hz : ∫ x, (pp ε x * ‖w x‖ - (w x).re) ∂ν = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    rw [integral_sub ip ir, er]; linarith
  have := (integral_eq_zero_iff_of_nonneg hn (ip.sub ir)).1 hz
  filter_upwards [this] with x hx
  simp only [Pi.zero_apply] at hx
  unfold pp at hx
  split_ifs at hx ⊢ with hb
  · have : (w x).re = ‖w x‖ := by linarith
    exact Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.1 this)
  · have a := Complex.re_le_norm (w x)
    have : ‖w x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    simpa using this

end GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
