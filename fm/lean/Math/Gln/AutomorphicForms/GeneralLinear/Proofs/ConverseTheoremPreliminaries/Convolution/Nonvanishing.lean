import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmallKernelNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem continuous_convolution_of_compactSupport {α : G k m → ℝ} (hα : Continuous α) (hc : HasCompactSupport α) {H : G k m → ℂ}
    (hH : Continuous H) : Continuous (cv α H) := by
  have e : cv α H = fun g => ∫ y in tsupport α, (α y : ℂ) * H (g * y) ∂Measure.haar := by
    funext g
    unfold cv
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hy]; simp
  rw [e]
  refine continuous_parametric_integral_of_continuous (f := fun g y => (α y : ℂ) * H (g * y)) ?_ hc
  exact (continuous_ofReal.comp (hα.comp continuous_snd)).mul (hH.comp (continuous_fst.mul continuous_snd))

theorem step {α : G k m → ℝ} (hα : Continuous α) (hc : HasCompactSupport α) (h0 : ∀ y, 0 ≤ α y)
    (h1 : 0 < α 1) {U : Set (G k m)} (hU : Function.support α ⊆ U) (h1U : (1 : G k m) ∈ U) (c : ℂ)
    {H : G k m → ℂ} (hH : Continuous H) (h : G k m) (hpos : ∀ y ∈ U, 0 < (c * H (h * y)).re) :
    0 < (c * cv α H h).re := by
  have hHc : Continuous fun y => H (h * y) := hH.comp (continuous_const.mul continuous_id)
  have hint : Integrable (fun y => c * ((α y : ℂ) * H (h * y))) (Measure.haar : Measure (G k m)) := by
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul ((continuous_ofReal.comp hα).mul hHc)) (hc.mono fun y hy => ?_)
    simp only [Function.mem_support] at hy ⊢
    intro ha; apply hy; simp [ha]
  have hre : (c * cv α H h).re = ∫ y, α y * (c * H (h * y)).re ∂Measure.haar := by
    unfold cv
    rw [← integral_const_mul]
    have := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
    simp only [Complex.reCLM_apply] at this
    rw [← this]
    congr 1; funext y
    rw [show c * ((α y : ℂ) * H (h * y)) = (α y : ℂ) * (c * H (h * y)) by ring, Complex.re_ofReal_mul]
  rw [hre]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (hα.mul (Complex.continuous_re.comp (continuous_const.mul hHc))) (hc.mono fun y hy => ?_) (fun y => ?_) ?_
  · simp only [Function.mem_support] at hy ⊢
    intro ha; apply hy; simp [ha]
  · by_cases hy : α y = 0
    · simp [hy]
    · exact mul_nonneg (h0 y) (hpos y (hU hy)).le
  · have := (mul_pos h1 (hpos 1 h1U)).ne'
    simpa only [mul_one] using this

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.St_nz := by
  intro _ k _ _ _ m F g hF hg
  set c := conj (F g) with hc'
  let W : Set (G k m) := {y | 0 < (c * F (g * y)).re}
  have hW : W ∈ 𝓝 (1 : G k m) := by
    refine IsOpen.mem_nhds (isOpen_lt continuous_const ?_) ?_
    · exact Complex.continuous_re.comp (continuous_const.mul (hF.comp (continuous_const.mul continuous_id)))
    · show 0 < (c * F (g * 1)).re
      rw [mul_one, show c * F g = (Complex.normSq (F g) : ℂ) by rw [hc', mul_comm]; exact Complex.mul_conj (F g)]
      rw [Complex.ofReal_re]; exact Complex.normSq_pos.2 hg
  obtain ⟨V1, hV1o, hV11, hV1⟩ := exists_open_nhds_one_mul_subset hW
  obtain ⟨V2, hV2o, hV21, hV2⟩ := exists_open_nhds_one_mul_subset (hV1o.mem_nhds hV11)
  refine ⟨V1 ∩ V2, inter_mem (hV1o.mem_nhds hV11) (hV2o.mem_nhds hV21), fun M α hα hs => ?_⟩
  have h1U : (1 : G k m) ∈ V1 ∩ V2 := ⟨hV11, hV21⟩
  have L0 : ∀ a ∈ V1 ∩ V2, ∀ b ∈ V1 ∩ V2, ∀ d ∈ V1 ∩ V2, 0 < (c * F (g * a * b * d)).re := by
    intro a ha b hb d hd
    have hab : a * b ∈ V1 := hV2 (Set.mul_mem_mul ha.2 hb.2)
    have := hV1 (Set.mul_mem_mul hab hd.1)
    simpa [W, mul_assoc] using this
  have L1 : ∀ a ∈ V1 ∩ V2, ∀ b ∈ V1 ∩ V2, 0 < (c * cv α F (g * a * b)).re := fun a ha b hb =>
    step hα.cont hα.cpt hα.pos.2 hα.pos.1 hs h1U c hF _ (fun d hd => L0 a ha b hb d hd)
  have L2 : ∀ a ∈ V1 ∩ V2, 0 < (c * cv α (cv α F) (g * a)).re := fun a ha =>
    step hα.cont hα.cpt hα.pos.2 hα.pos.1 hs h1U c (continuous_convolution_of_compactSupport hα.cont hα.cpt hF) _ (fun b hb => L1 a ha b hb)
  have L3 : 0 < (c * cv α (cv α (cv α F)) g).re :=
    step hα.cont hα.cpt hα.pos.2 hα.pos.1 hs h1U c (continuous_convolution_of_compactSupport hα.cont hα.cpt (continuous_convolution_of_compactSupport hα.cont hα.cpt hF)) _
      (fun a ha => L2 a ha)
  intro h0
  rw [h0, mul_zero, Complex.zero_re] at L3
  exact lt_irrefl _ L3

end GeneralLinearForms.Proofs₂.SmallKernelNonvanishing
