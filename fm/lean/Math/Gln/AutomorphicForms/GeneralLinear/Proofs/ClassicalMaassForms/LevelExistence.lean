import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.LevelGroupLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassFormLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.St_base → ArchimedeanModels.LevelKernelWithSmallSupportExists → KernelsHeckeCharacters.KernelConvolutionProperties → ExistsKernelOfUnitLevel := by
  intro hB hC _ hK hcv k _ _ _ n T w g₀ hw hfx hg
  have B := hB k
  have C := hC k n
  set c := conj (w g₀) with hc'
  let W : Set (G k n) := {y | 0 < (c * w (g₀ * y)).re}
  have hW : W ∈ 𝓝 (1 : G k n) := by
    refine IsOpen.mem_nhds (isOpen_lt continuous_const ?_) ?_
    · exact Complex.continuous_re.comp (continuous_const.mul (hw.comp (continuous_const.mul continuous_id)))
    · show 0 < (c * w (g₀ * 1)).re
      rw [mul_one, show c * w g₀ = (Complex.normSq (w g₀) : ℂ) by rw [hc', mul_comm]; exact Complex.mul_conj (w g₀)]
      rw [Complex.ofReal_re]; exact Complex.normSq_pos.2 hg
  obtain ⟨V1, hV1o, hV11, hV1⟩ := exists_open_nhds_one_mul_subset hW
  obtain ⟨V2, hV2o, hV21, hV2⟩ := exists_open_nhds_one_mul_subset (hV1o.mem_nhds hV11)
  obtain ⟨ε, M₀, hε, hM₀, hnear⟩ := C.nhd' (V1 ∩ V2) (inter_mem (hV1o.mem_nhds hV11) (hV2o.mem_nhds hV21))
  obtain ⟨M, hM, hMT, hMo⟩ := exists_modulus_trivial_on_finset B T M₀ hM₀
  have hMT' : ∀ v ∈ T, ‖pv v M.val‖ = 1 := fun v hv => by rw [hMT v hv, norm_one]
  have hU : {u : GL (Fin n) (EE k) | ‖u.val - 1‖ ≤ ε} ∈ 𝓝 (1 : GL (Fin n) (EE k)) := by
    have cc : Continuous fun u : GL (Fin n) (EE k) => ‖u.val - 1‖ :=
      continuous_norm.comp (Units.continuous_val.sub continuous_const)
    refine Filter.mem_of_superset ((cc.isOpen_preimage _ isOpen_Iio).mem_nhds ?_) fun y (hy : _ < ε) => show _ ≤ ε from le_of_lt hy
    show ‖(1 : GL (Fin n) (EE k)).val - 1‖ < ε
    rw [Units.val_one, sub_self, norm_zero]; exact hε
  obtain ⟨α, hα, hαU⟩ := hK k n M _ hU
  refine ⟨M, α, hM, hMT', hα, ?_⟩
  have red : ∀ y, α y ≠ 0 → ∃ y' ∈ V1 ∩ V2, ∀ F : G k n → ℂ, FxT T F → ∀ g, F (g * y) = F (g * y') := by
    intro y hy
    have hf := hα.fin y hy
    have hgv : ∀ v, gv v ((jE (glInfiniteComponent y))⁻¹ * y) = gv v y := fun v => by
      rw [map_mul, map_inv, (C.jE (glInfiniteComponent y)).2 v, inv_one, one_mul]
    obtain ⟨y', y1, y2⟩ := C.ex (glInfiniteComponent y) (fun v => if v ∈ T then 1 else gv v y) (by
      refine Filter.Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ T
      · simp only [hv, if_true]; exact one_mem _
      · simp only [hv, if_false]; rw [← hgv v]; exact (hf.2.2 v).1)
    refine ⟨y', hnear y' ⟨by rw [y1]; exact hαU y hy, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩, fun F hF g => ?_⟩
    · rw [y2]
      by_cases hv : v ∈ T
      · simp only [hv, if_true]
        exact ⟨one_mem _, fun a b => by simp⟩
      · simp only [hv, if_false]
        rw [← hgv v, ← hMo v hv]; exact hf.2.2 v
    · refine mv C T hF g T (Finset.Subset.refl T) y y' y1.symm (fun v hv => ?_) fun v hv => ?_
      · rw [y2]; simp [hv]
      · rw [y2]; simp only [hv, if_true]
        exact ⟨by rw [← hgv v]; exact (hf.2.2 v).1, one_mem _⟩
  have fx : ∀ F : G k n → ℂ, Continuous F → FxT T (cv α F) := fun F hF v hv x hx g =>
    (hcv k n M α F hα hF).2.1 _ g (nearJ B C M v (hMT' v hv) x hx)
  have h1s : (1 : G k n) ∈ Function.support α := hα.pos.1.ne'
  have st : ∀ F : G k n → ℂ, Continuous F → FxT T F → ∀ h, (∀ y ∈ V1 ∩ V2, 0 < (c * F (h * y)).re) → 0 < (c * cv α F h).re := by
    intro F hF hFx h hp
    refine KernelConvolutionNonvanishing.step hα.cont hα.cpt hα.pos.2 hα.pos.1 (Set.Subset.refl _) h1s c hF h fun y hy => ?_
    obtain ⟨y', hy', e⟩ := red y hy
    rw [e F hFx h]; exact hp y' hy'
  have c1 := (hcv k n M α w hα hw).1
  have c2 := (hcv k n M α _ hα c1).1
  have L0 : ∀ a ∈ V1 ∩ V2, ∀ b ∈ V1 ∩ V2, ∀ d ∈ V1 ∩ V2, 0 < (c * w (g₀ * a * b * d)).re := by
    intro a ha b hb d hd
    have hab : a * b ∈ V1 := hV2 (Set.mul_mem_mul ha.2 hb.2)
    have := hV1 (Set.mul_mem_mul hab hd.1)
    simpa [W, mul_assoc] using this
  have L1 : ∀ a ∈ V1 ∩ V2, ∀ b ∈ V1 ∩ V2, 0 < (c * cv α w (g₀ * a * b)).re := fun a ha b hb =>
    st w hw hfx _ fun d hd => L0 a ha b hb d hd
  have L2 : ∀ a ∈ V1 ∩ V2, 0 < (c * cv α (cv α w) (g₀ * a)).re := fun a ha =>
    st _ c1 (fx w hw) _ fun b hb => L1 a ha b hb
  have L3 : 0 < (c * cv α (cv α (cv α w)) g₀).re := st _ c2 (fx _ c1) _ fun a ha => L2 a ha
  intro h0
  rw [h0, Pi.zero_apply, mul_zero, Complex.zero_re] at L3
  exact lt_irrefl _ L3

end GeneralLinearForms.Proofs₂.MaassFormLevel
