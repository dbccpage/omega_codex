import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate

namespace TranslatedSectionZeroSum

private lemma eventually_eq_of_mem_discrete {X E : Type} [TopologicalSpace X] [AddCommGroup E]
    [TopologicalSpace E] {Λ' : AddSubgroup E} [DiscreteTopology Λ'] {f : X → E} {y : X}
    (hc : ContinuousAt f y) (hl : ∀ᶠ z in 𝓝 y, f z ∈ Λ') : ∀ᶠ z in 𝓝 y, f z = f y := by
  have hy : f y ∈ Λ' := hl.self_of_nhds
  obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.mp (isOpen_discrete ({⟨f y, hy⟩} : Set Λ'))
  have hyt : f y ∈ t := by
    have : (⟨f y, hy⟩ : Λ') ∈ Subtype.val ⁻¹' t := by rw [hte]; rfl
    exact this
  filter_upwards [hc (ht.mem_nhds hyt), hl] with z hz hzl
  have : (⟨f z, hzl⟩ : Λ') ∈ Subtype.val ⁻¹' t := hz
  rw [hte] at this
  simpa using congrArg Subtype.val this

variable [UptoLocalSum] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {Λ' : AddSubgroup W'} [DiscreteTopology Λ'] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {β : W →L[ℂ] W'}

private lemma eventually_sum_sub_mem (m : c.toSurf.Map Λ') (hs : Level Λ n s)
    (hβ : ∀ v w, ⟪w, β v⟫_ℂ = c.int fun P => m.curve.form w P * conj (c.form v P))
    {e : W} {Z : Multiset c.C} (hZ : c.Zeros n s e Z) :
    ∀ᶠ y in 𝓝 e, ∃ Y, c.Zeros n s y Y ∧ m.curve.sum Y - n • β y - (m.curve.sum Z - n • β e) ∈ Λ' := by
  obtain ⟨G, hGa, -, hGe⟩ := hZ.local_sum hs m hβ
  have hd : ∀ᶠ y in 𝓝 e, fderiv ℂ G y = (n : ℂ) • β := by
    filter_upwards [hGa.eventually_analyticAt, hGe, hGe.eventually_nhds] with y hya hy hyev
    obtain ⟨Y, hY, -⟩ := hy
    obtain ⟨G', hG'a, hG'd, hG'e⟩ := hY.local_sum hs m hβ
    have hlat : ∀ᶠ z in 𝓝 y, G z - G' z ∈ Λ' := by
      filter_upwards [hyev, hG'e] with z h1 h2
      obtain ⟨Y1, h1, h1'⟩ := h1
      obtain ⟨Y2, h2, h2'⟩ := h2
      rw [h1.unique h2] at h1'
      have := Λ'.sub_mem h2' h1'
      convert this using 1
      abel
    have hconst := eventually_eq_of_mem_discrete (hya.continuousAt.sub hG'a.continuousAt) hlat
    have hG : G =ᶠ[𝓝 y] fun z => G' z + (G y - G' y) := by
      filter_upwards [hconst] with z hz
      simp only [Pi.sub_apply] at hz
      rw [← hz]
      abel
    rw [hG.fderiv_eq, fderiv_add_const, hG'd]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and (hGa.eventually_analyticAt.and hGe))
  obtain ⟨a, ha⟩ := (isOpen_ball (x := e) (ε := r)).exists_eq_add_of_fderiv_eq
    (convex_ball e r).isPreconnected (fun y hy => (hball y hy).2.1.differentiableAt.differentiableWithinAt)
    (((n : ℂ) • β).differentiable.differentiableOn) (fun y hy => by
      rw [(hball y hy).1, ContinuousLinearMap.fderiv])
  obtain ⟨Y0, hY0, hY0G⟩ := (hball e (mem_ball_self hr)).2.2
  rw [← hZ.unique hY0] at hY0G
  filter_upwards [ball_mem_nhds e hr] with y hy
  obtain ⟨Y, hY, hYG⟩ := (hball y hy).2.2
  refine ⟨Y, hY, ?_⟩
  have hGy := ha hy
  have hGe' := ha (mem_ball_self hr)
  simp only [FunLike.coe_smul, Pi.smul_apply, Nat.cast_smul_eq_nsmul] at hGy hGe'
  have := Λ'.sub_mem hYG hY0G
  convert this using 1
  rw [hGy, hGe']
  abel

private lemma zeroSum : ZeroSum := by
  intro W _ _ _ Λ _ W' _ _ _ Λ' _ c m n s β hs hβ
  obtain ⟨z0, hz0⟩ : ∃ z, s z ≠ 0 := Function.ne_iff.mp hs.2.2
  obtain ⟨P0⟩ : Nonempty c.C := inferInstance
  have hVU : ∀ z, hol n s z ≠ 0 → ∃ Z, c.Zeros n s (c.x P0 - z) Z := fun z hz =>
    (c.exists_zeros hs _).mpr ⟨P0, by rw [sub_sub_cancel]; exact right_ne_zero_of_mul hz⟩
  have hVpre : IsPreconnected ((fun z => c.x P0 - z) '' {z | hol n s z ≠ 0}) :=
    (isPreconnected_ne_zero (f := hol n s) hs.2.1).image _ (by fun_prop : Continuous fun z : W => c.x P0 - z).continuousOn
  have hdense : Dense ((fun z => c.x P0 - z) '' {z | hol n s z ≠ 0}) :=
    DenseRange.dense_image
      (Function.Surjective.denseRange fun w => ⟨c.x P0 - w, sub_sub_cancel _ _⟩) (by fun_prop)
      ((Level.dense hs).mono fun z hz => mul_ne_zero (exp_ne_zero _) hz)
  have hUpre : IsPreconnected {e | ∃ Z, c.Zeros n s e Z} :=
    hVpre.subset_closure (by rintro _ ⟨z, hz, rfl⟩; exact hVU z hz)
      (fun e _ => by rw [hdense.closure_eq]; trivial)
  obtain ⟨Z0, hZ0⟩ := hVU z0 (mul_ne_zero (exp_ne_zero _) hz0)
  set e0 := c.x P0 - z0
  set c0 := m.curve.sum Z0 - n • β e0
  have hA : IsOpen {e | ∃ Z, c.Zeros n s e Z ∧ m.curve.sum Z - n • β e - c0 ∈ Λ'} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro e ⟨Z, hZ, hZc⟩
    filter_upwards [eventually_sum_sub_mem m hs hβ hZ] with y hy
    obtain ⟨Y, hY, hYc⟩ := hy
    exact ⟨Y, hY, by convert Λ'.add_mem hYc hZc using 1; abel⟩
  have hB : IsOpen {e | ∃ Z, c.Zeros n s e Z ∧ m.curve.sum Z - n • β e - c0 ∉ Λ'} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro e ⟨Z, hZ, hZc⟩
    filter_upwards [eventually_sum_sub_mem m hs hβ hZ] with y hy
    obtain ⟨Y, hY, hYc⟩ := hy
    exact ⟨Y, hY, fun h => hZc (by convert Λ'.sub_mem h hYc using 1; abel)⟩
  have hmain : ∀ e Z, c.Zeros n s e Z → m.curve.sum Z - n • β e - c0 ∈ Λ' := by
    intro e Z hZ
    by_contra h
    obtain ⟨y, -, ⟨Y1, h1, h1'⟩, ⟨Y2, h2, h2'⟩⟩ := hUpre _ _ hA hB
      (by
        rintro y ⟨Y, hY⟩
        by_cases hy : m.curve.sum Y - n • β y - c0 ∈ Λ'
        · exact Or.inl ⟨Y, hY, hy⟩
        · exact Or.inr ⟨Y, hY, hy⟩)
      ⟨e0, ⟨Z0, hZ0⟩, Z0, hZ0, by simp [c0]⟩ ⟨e, ⟨Z, hZ⟩, Z, hZ, h⟩
    rw [h1.unique h2] at h1'
    exact h2' h1'
  refine ⟨n • β e0 - m.curve.sum Z0, fun e Z hZ => ?_⟩
  convert hmain e Z hZ using 1
  simp only [c0]
  abel

private lemma integral (h : HasTheta) : Integral := by
  intro W _ _ _ Λ c hP
  have : DiscreteTopology Λ := hP.1
  obtain ⟨s, hs⟩ := h W Λ hP
  have hl : Level Λ 1 s := Theta.level hs
  have keep : ∀ α : W →L[ℂ] W, (∀ v w, c.gram v w = ⟪v, α w⟫_ℂ) → ∀ l ∈ Λ, α l ∈ Λ := by
    intro α hα l hl'
    obtain ⟨κ, hκ⟩ := zeroSum W Λ W Λ c c.toMap 1 s α hl (fun v w => (hα w v).symm)
    obtain ⟨z0, hz0⟩ : ∃ z, s z ≠ 0 := Function.ne_iff.mp hl.2.2
    obtain ⟨P0⟩ : Nonempty c.C := inferInstance
    obtain ⟨Z, hZ⟩ := (c.exists_zeros hl (c.x P0 - z0)).mpr ⟨P0, by rwa [sub_sub_cancel]⟩
    have h1 := hκ _ Z hZ
    have h2 := hκ _ Z (hZ.add hl hl')
    convert Λ.sub_mem h1 h2 using 1
    rw [map_add, one_smul, one_smul]
    abel
  refine ⟨keep, fun x hx y hy => ?_⟩
  obtain ⟨α, -, hα, -⟩ := c.exists_class
  obtain ⟨k, hk⟩ := (hP.2 (α y)).mp (keep α hα y hy) x hx
  refine ⟨-k, ?_⟩
  rw [hα, ← inner_conj_symm, Complex.conj_im]
  simp only [sy] at hk
  rw [hk]
  push_cast
  ring

end TranslatedSectionZeroSum

theorem curveZeroSumLemmas_holds : CurveZeroSumLemmasOf := by
  intro
  exact ⟨TranslatedSectionZeroSum.zeroSum, TranslatedSectionZeroSum.integral⟩

end AbcNumberFields.Torelli
