import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem openSubgroupIndicators_holds : existsCosetSpaceIndicator p := by
  intro F _ _ _ C V hVo hCV
  classical
  have hVc : IsClosed (V : Set F) := Subgroup.isClosed_of_isOpen V hVo
  let g : F → ZMod p := fun x => if x ∈ V then 1 else 0
  have hglc : IsLocallyConstant g := by
    intro s
    by_cases h1 : (1 : ZMod p) ∈ s <;> by_cases h0 : (0 : ZMod p) ∈ s
    · convert isOpen_univ
      ext x
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, g]
      split_ifs <;> assumption
    · convert hVo
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, g]
      split_ifs with hx <;> simp [hx, h1, h0]
    · convert hVc.isOpen_compl
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, g]
      split_ifs with hx <;> simp [hx, h1, h0]
    · convert isOpen_empty
      ext x
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, g]
      split_ifs <;> assumption
  have hg : ∀ x y : F, (QuotientGroup.leftRel C) x y → g x = g y := by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h
    have hxy : x ∈ V ↔ y ∈ V := by
      constructor
      · intro hx
        have : y = x * (x⁻¹ * y) := by group
        rw [this]; exact V.mul_mem hx (hCV h)
      · intro hy
        have : x = y * (x⁻¹ * y)⁻¹ := by group
        rw [this]; exact V.mul_mem hy (V.inv_mem (hCV h))
    simp only [g, hxy]
  let f0 : F ⧸ C → ZMod p := Quotient.lift g hg
  have hlc : IsLocallyConstant f0 := by
    intro s
    rw [← (QuotientGroup.isQuotientMap_mk C).isOpen_preimage]
    exact hglc s
  exact ⟨⟨f0, hlc⟩, fun x => rfl⟩

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {X : Type}
  [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]

theorem one_measureSmul (μ : measureModP p X) : measureSmul p (1 : F) μ = μ := by
  ext f
  show μ (LocallyConstant.comap (smulContinuousMap (1 : F)) f) = μ f
  congr 1
  ext e
  simp [LocallyConstant.coe_comap, smulContinuousMap]

theorem mul_measureSmul (x y : F) (μ : measureModP p X) : measureSmul p (x * y) μ = measureSmul p x (measureSmul p y μ) := by
  ext f
  show μ (LocallyConstant.comap (smulContinuousMap (x * y)) f) =
    μ (LocallyConstant.comap (smulContinuousMap y) (LocallyConstant.comap (smulContinuousMap x) f))
  congr 1
  ext e
  simp [LocallyConstant.coe_comap, smulContinuousMap, mul_smul]

theorem measureSmul_sub_distrib (x : F) (μ ν : measureModP p X) : measureSmul p x (μ - ν) = measureSmul p x μ - measureSmul p x ν := rfl

theorem measureSmul_neg (x : F) (μ : measureModP p X) : measureSmul p x (-μ) = -measureSmul p x μ := rfl

theorem map_one_eq_zero_of_crossed (u : F → measureModP p X) (hu : ∀ g h, u (g * h) = u g + measureSmul p g (u h)) :
    u 1 = 0 := by
  have h := hu 1 1
  rw [mul_one, one_measureSmul] at h
  have h2 : u 1 + u 1 = u 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem map_inv_of_crossed (u : F → measureModP p X) (hu : ∀ g h, u (g * h) = u g + measureSmul p g (u h)) (g : F) :
    u g⁻¹ = -measureSmul p g⁻¹ (u g) := by
  have h := hu g⁻¹ g
  rw [inv_mul_cancel, map_one_eq_zero_of_crossed p u hu] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem measureCoboundary_mul (m : measureModP p X) (g h : F) :
    measureCoboundary p m (g * h) = measureCoboundary p m g + measureSmul p g (measureCoboundary p m h) := by
  simp only [measureCoboundary, measureSmul_sub_distrib, mul_measureSmul]
  abel

def crossedMapEqualizer (u v : F → measureModP p X) (hu : ∀ g h, u (g * h) = u g + measureSmul p g (u h))
    (hv : ∀ g h, v (g * h) = v g + measureSmul p g (v h)) : Subgroup F where
  carrier := {x | u x = v x}
  one_mem' := by
    show u 1 = v 1
    rw [map_one_eq_zero_of_crossed p u hu, map_one_eq_zero_of_crossed p v hv]
  mul_mem' := by
    intro a b ha hb
    show u (a * b) = v (a * b)
    rw [hu, hv, show u a = v a from ha, show u b = v b from hb]
  inv_mem' := by
    intro a ha
    show u a⁻¹ = v a⁻¹
    rw [map_inv_of_crossed p u hu, map_inv_of_crossed p v hv, show u a = v a from ha]

end

theorem eventually_comap_translation {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (C : Subgroup F) (f : locallyConstantModP p (F ⧸ C)) (x₀ : F) :
    ∀ᶠ x in nhds x₀, LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) x) f =
      LocallyConstant.comap (smulContinuousMap x₀) f := by
  have hlc : IsLocallyConstant fun z : F × (F ⧸ C) => f (z.1 • z.2) :=
    f.isLocallyConstant.comp_continuous continuous_smul
  have hlc2 : IsLocallyConstant fun q : F ⧸ C => f (x₀ • q) :=
    f.isLocallyConstant.comp_continuous (continuous_const_smul x₀)
  have hK := (isCompact_univ (X := F ⧸ C)).eventually_forall_of_forall_eventually
    (x₀ := x₀) (P := fun x q => f (x • q) = f (x₀ • q)) (by
      intro q _
      have e1 := (IsLocallyConstant.iff_eventually_eq _).1 hlc (x₀, q)
      have e2 := (continuous_snd.tendsto (x₀, q)).eventually
        ((IsLocallyConstant.iff_eventually_eq _).1 hlc2 q)
      filter_upwards [e1, e2] with z h1 h2
      exact h1.trans h2.symm)
  filter_upwards [hK] with x hx
  ext q
  exact hx q (Set.mem_univ q)

theorem crossedMapsOnProcyclic_holds : crossedMapKillingInvariantsLemma p := by
  intro F _ _ _ _ _ _ C u hu c hc
  classical
  let T : locallyConstantModP p (F ⧸ C) →ₗ[ZMod p] locallyConstantModP p (F ⧸ C) :=
    LinearMap.id - LocallyConstant.comapₗ (ZMod p) (smulContinuousMap (X := F ⧸ C) c)
  have hT : ∀ f, T f = f - LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) c) f := fun f => rfl
  have hker : LinearMap.ker T ≤ LinearMap.ker (u c) := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    apply hc
    intro q
    have := congrArg (fun h : locallyConstantModP p (F ⧸ C) => h q) hf
    simp only [hT, LocallyConstant.sub_apply, LocallyConstant.zero_apply,
      LocallyConstant.coe_comap, Function.comp_apply, smulContinuousMap, ContinuousMap.coe_mk] at this
    exact (sub_eq_zero.1 this).symm
  let φ : LinearMap.range T →ₗ[ZMod p] ZMod p :=
    ((LinearMap.ker T).liftQ (u c) hker).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨m, hm⟩ := LinearMap.exists_extend φ
  have hmT : ∀ f, m (T f) = u c f := by
    intro f
    have h1 := congrArg (fun L => L ⟨T f, LinearMap.mem_range_self T f⟩) hm
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
    rw [h1]
    simp only [φ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  refine ⟨m, ?_⟩
  have hcm : u c = measureCoboundary p m c := by
    ext f
    show u c f = m f - m (LocallyConstant.comap (smulContinuousMap c) f)
    rw [← map_sub, ← hT, hmT]
  let E := crossedMapEqualizer p u (measureCoboundary p m) hu.1 (measureCoboundary_mul p m)
  have hcE : c ∈ E := hcm
  have hEc : IsClosed (E : Set F) := by
    have : (E : Set F) = ⋂ f : locallyConstantModP p (F ⧸ C), {x | u x f = measureCoboundary p m x f} := by
      ext x
      simp only [Set.mem_iInter]
      constructor
      · intro h f; exact congrArg (fun μ => μ f) (show u x = measureCoboundary p m x from h)
      · intro h; exact LinearMap.ext h
    rw [this]
    refine isClosed_iInter fun f => ?_
    have h1 : IsLocallyConstant fun x : F => u x f := hu.2 f
    have h2 : IsLocallyConstant fun x : F => measureCoboundary p m x f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x₀
      filter_upwards [eventually_comap_translation p C f x₀] with x hx
      show m f - m (LocallyConstant.comap (smulContinuousMap x) f) =
        m f - m (LocallyConstant.comap (smulContinuousMap x₀) f)
      rw [hx]
    exact isClosed_eq ((IsLocallyConstant.iff_continuous _).1 h1)
      ((IsLocallyConstant.iff_continuous _).1 h2)
  have hle : Cyc c ≤ E :=
    Subgroup.topologicalClosure_minimal _ (by rwa [Subgroup.zpowers_le]) hEc
  intro x hx
  exact hle hx

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
