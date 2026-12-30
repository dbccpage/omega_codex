import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.QuadraticDefect
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.CrossedMapsVanish
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.InvariantMeasuresVanish

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section gen
variable {F Y : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace Y]
  [MulAction F Y] [ContinuousSMul F Y]

def stableSubsetAction (U : Set Y) (hst : ∀ (g : F) z, z ∈ U → g • z ∈ U) : MulAction F U where
  smul g z := ⟨g • z.1, hst g z.1 z.2⟩
  one_smul z := Subtype.ext (one_smul F z.1)
  mul_smul g h z := Subtype.ext (mul_smul g h z.1)

theorem stableSet_restricted_action (U : Set Y) (hst : ∀ (g : F) z, z ∈ U → g • z ∈ U) :
    letI := stableSubsetAction U hst; ContinuousSMul F U := by
  letI := stableSubsetAction U hst
  exact ⟨continuous_induced_rng.2
    ((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) :
      Continuous fun q : F × U => q.1 • (q.2 : Y))⟩

open Classical in
def extendByZeroClopen (U : Set Y) (hU : IsClopen U) (ψ : locallyConstantModP p U) : locallyConstantModP p Y where
  toFun y := if h : y ∈ U then ψ ⟨y, h⟩ else 0
  isLocallyConstant := by
    intro s
    have hs : (fun y => if h : y ∈ U then ψ ⟨y, h⟩ else (0 : ZMod p)) ⁻¹' s =
        Subtype.val '' (ψ ⁻¹' s) ∪ (Uᶜ ∩ {_y | (0 : ZMod p) ∈ s}) := by
      ext y
      by_cases hy : y ∈ U
      · simp [hy]
      · simp [hy]
    rw [hs]
    exact (hU.isOpen.isOpenMap_subtype_val _ (ψ.isLocallyConstant s)).union
      (hU.isClosed.isOpen_compl.inter isOpen_const)

theorem clopenExtend_apply_of_mem (U : Set Y) (hU : IsClopen U) (ψ : locallyConstantModP p U) (y : Y) (hy : y ∈ U) :
    extendByZeroClopen p U hU ψ y = ψ ⟨y, hy⟩ := by
  exact dif_pos hy

theorem clopenExtend_apply_of_not_mem (U : Set Y) (hU : IsClopen U) (ψ : locallyConstantModP p U) (y : Y) (hy : y ∉ U) :
    extendByZeroClopen p U hU ψ y = 0 := by
  exact dif_neg hy

def extendByZeroClopenLinear (U : Set Y) (hU : IsClopen U) : locallyConstantModP p U →ₗ[ZMod p] locallyConstantModP p Y where
  toFun := extendByZeroClopen p U hU
  map_add' ψ ψ' := by
    ext y
    by_cases hy : y ∈ U
    · simp only [LocallyConstant.add_apply, clopenExtend_apply_of_mem p U hU _ y hy]
    · simp only [LocallyConstant.add_apply, clopenExtend_apply_of_not_mem p U hU _ y hy, add_zero]
  map_smul' s ψ := by
    ext y
    by_cases hy : y ∈ U
    · simp only [LocallyConstant.smul_apply, RingHom.id_apply, clopenExtend_apply_of_mem p U hU _ y hy]
    · simp only [LocallyConstant.smul_apply, RingHom.id_apply, clopenExtend_apply_of_not_mem p U hU _ y hy,
        smul_zero]

def restrictLocallyConstant (U : Set Y) : locallyConstantModP p Y →ₗ[ZMod p] locallyConstantModP p U :=
  LocallyConstant.comapₗ (ZMod p) ⟨Subtype.val, continuous_subtype_val⟩

theorem clopenExtend_restrict_eq_self (U : Set Y) (hU : IsClopen U) (φ : locallyConstantModP p Y) (hφ : ∀ y, y ∉ U → φ y = 0) :
    extendByZeroClopen p U hU (restrictLocallyConstant p U φ) = φ := by
  ext y
  by_cases hy : y ∈ U
  · rw [clopenExtend_apply_of_mem p U hU _ y hy]
    rfl
  · rw [clopenExtend_apply_of_not_mem p U hU _ y hy, hφ y hy]

theorem smul_not_mem_of_stable (U : Set Y) (hst : ∀ (g : F) z, z ∈ U → g • z ∈ U) (g : F) (y : Y) (hy : y ∉ U) :
    g • y ∉ U := fun h => hy (by simpa using hst g⁻¹ _ h)

theorem clopenExtend_comap (U : Set Y) (hU : IsClopen U) (hst : ∀ (g : F) z, z ∈ U → g • z ∈ U)
    (g : F) (ψ : locallyConstantModP p U) :
    letI := stableSubsetAction U hst; haveI := stableSet_restricted_action U hst
    extendByZeroClopen p U hU (LocallyConstant.comap (smulContinuousMap (X := U) g) ψ) =
      LocallyConstant.comap (smulContinuousMap (X := Y) g) (extendByZeroClopen p U hU ψ) := by
  letI := stableSubsetAction U hst
  haveI := stableSet_restricted_action U hst
  ext y
  by_cases hy : y ∈ U
  · rw [clopenExtend_apply_of_mem p U hU _ y hy, LocallyConstant.coe_comap_apply,
      LocallyConstant.coe_comap_apply]
    show ψ (g • ⟨y, hy⟩) = extendByZeroClopen p U hU ψ (g • y)
    rw [clopenExtend_apply_of_mem p U hU _ _ (hst g y hy)]
    rfl
  · rw [clopenExtend_apply_of_not_mem p U hU _ y hy, LocallyConstant.coe_comap_apply]
    show 0 = extendByZeroClopen p U hU ψ (g • y)
    rw [clopenExtend_apply_of_not_mem p U hU _ _ (smul_not_mem_of_stable U hst g y hy)]

theorem stableRestrict_comap (U : Set Y) (hst : ∀ (g : F) z, z ∈ U → g • z ∈ U) (g : F) (φ : locallyConstantModP p Y) :
    letI := stableSubsetAction U hst; haveI := stableSet_restricted_action U hst
    LocallyConstant.comap (smulContinuousMap (X := U) g) (restrictLocallyConstant p U φ) =
      restrictLocallyConstant p U (LocallyConstant.comap (smulContinuousMap (X := Y) g) φ) := by
  letI := stableSubsetAction U hst
  haveI := stableSet_restricted_action U hst
  ext y
  rfl

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [CompactSpace Y] [T2Space Y]
  [TotallyDisconnectedSpace Y]

theorem exists_coboundary_on_free_clopen (hV0 : regularCrossedMapsCoboundary p F) (U : Set Y) (hU : IsClopen U)
    (hst : ∀ (g : F) z, z ∈ U → g • z ∈ U) (hfr : ∀ (g : F) z, z ∈ U → g • z = z → g = 1)
    (u : F → measureModP p Y) (hu : isCrossedMeasureMap p u) :
    ∃ ν : measureModP p Y, ∀ x φ, (∀ y, y ∉ U → φ y = 0) →
      u x φ = ν φ - ν (LocallyConstant.comap (smulContinuousMap x) φ) := by
  letI := stableSubsetAction U hst
  haveI := stableSet_restricted_action U hst
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  let v : F → zmodMeasure p U := fun x => (u x).comp (extendByZeroClopenLinear p U hU)
  have hv : isZModMeasureCrossedMap p v := by
    refine ⟨fun g h => ?_, fun ψ => hu.2 _⟩
    ext ψ
    show u (g * h) (extendByZeroClopen p U hU ψ) =
      u g (extendByZeroClopen p U hU ψ) + u h (extendByZeroClopen p U hU (LocallyConstant.comap (smulContinuousMap g) ψ))
    rw [hu.1 g h, clopenExtend_comap p U hU hst]
    rfl
  obtain ⟨μ, hμ⟩ := crossedMapsCoboundaryOfFree_holds p F hV0 U
    (fun g z hz => hfr g z.1 z.2 (congrArg Subtype.val hz)) v hv
  refine ⟨μ.comp (restrictLocallyConstant p U), fun x φ hφ => ?_⟩
  have h1 := LinearMap.congr_fun (hμ x) (restrictLocallyConstant p U φ)
  have h2 : v x (restrictLocallyConstant p U φ) = u x φ := by
    show u x (extendByZeroClopen p U hU (restrictLocallyConstant p U φ)) = u x φ
    rw [clopenExtend_restrict_eq_self p U hU φ hφ]
  rw [← h2, h1]
  show μ (restrictLocallyConstant p U φ) - μ (LocallyConstant.comap (smulContinuousMap x) (restrictLocallyConstant p U φ)) = _
  rw [stableRestrict_comap p U hst]
  rfl

theorem coboundary_unique_on_free_clopen (hP : ProP p F) (hI : Infinite F) (U : Set Y) (hU : IsClopen U)
    (hst : ∀ (g : F) z, z ∈ U → g • z ∈ U) (hfr : ∀ (g : F) z, z ∈ U → g • z = z → g = 1)
    (u : F → measureModP p Y) (ν₁ ν₂ : measureModP p Y)
    (h₁ : ∀ x φ, (∀ y, y ∉ U → φ y = 0) → u x φ = ν₁ φ - ν₁ (LocallyConstant.comap (smulContinuousMap x) φ))
    (h₂ : ∀ x φ, (∀ y, y ∉ U → φ y = 0) → u x φ = ν₂ φ - ν₂ (LocallyConstant.comap (smulContinuousMap x) φ))
    (φ : locallyConstantModP p Y) (hφ : ∀ y, y ∉ U → φ y = 0) : ν₁ φ = ν₂ φ := by
  letI := stableSubsetAction U hst
  haveI := stableSet_restricted_action U hst
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  let μ : zmodMeasure p U := (ν₁ - ν₂).comp (extendByZeroClopenLinear p U hU)
  have hvan : ∀ ψ : locallyConstantModP p U, ∀ y, y ∉ U → extendByZeroClopen p U hU ψ y = 0 :=
    fun ψ y hy => clopenExtend_apply_of_not_mem p U hU ψ y hy
  have hinv : ∀ g : F, zmodMeasureAction p g μ = μ := by
    intro g
    ext ψ
    show (ν₁ - ν₂) (extendByZeroClopen p U hU (LocallyConstant.comap (smulContinuousMap g) ψ)) =
      (ν₁ - ν₂) (extendByZeroClopen p U hU ψ)
    rw [clopenExtend_comap p U hU hst]
    have e1 := h₁ g _ (hvan ψ)
    have e2 := h₂ g _ (hvan ψ)
    simp only [LinearMap.sub_apply]
    linear_combination e1 - e2
  have h0 := invariantMeasureEqZeroOfFree_holds p F hP hI U (fun g z hz => hfr g z.1 z.2 (congrArg Subtype.val hz)) μ hinv
  have h3 := LinearMap.congr_fun h0 (restrictLocallyConstant p U φ)
  change (ν₁ - ν₂) (extendByZeroClopen p U hU (restrictLocallyConstant p U φ)) = 0 at h3
  rw [clopenExtend_restrict_eq_self p U hU φ hφ, LinearMap.sub_apply, sub_eq_zero] at h3
  exact h3

theorem exists_stable_clopen_support_off_closed (Δ : Set Y) (hΔ : ∀ (g : F) y, y ∈ Δ → g • y ∈ Δ) (σ : C(Y, Y))
    (hσσ : ∀ y, σ (σ y) = y) (hσF : ∀ (g : F) y, σ (g • y) = g • σ y) (hσΔ : ∀ y ∈ Δ, σ y = y)
    (φ : locallyConstantModP p Y) (hφ : ∀ y ∈ Δ, φ y = 0) :
    ∃ U : Set Y, IsClopen U ∧ (∀ (g : F) z, z ∈ U → g • z ∈ U) ∧ (∀ z ∈ U, z ∉ Δ) ∧
      (∀ z ∈ U, σ z ∈ U) ∧ ∀ y, y ∉ U → φ y = 0 := by
  have hC : IsClopen {y | φ y ≠ 0} := (φ.isLocallyConstant.isClopen_fiber 0).compl
  let T : Set Y := {y | φ y ≠ 0} ∪ σ ⁻¹' {y | φ y ≠ 0}
  have hT : IsClopen T := hC.union (hC.preimage σ.continuous)
  have hTσ : ∀ w ∈ T, σ w ∈ T := by
    intro w hw
    rcases hw with hw | hw
    · right
      show φ (σ (σ w)) ≠ 0
      rw [hσσ]
      exact hw
    · left
      exact hw
  let U : Set Y := {y | ∃ g : F, g • y ∈ T}
  have hUo : IsOpen U := by
    have : U = ⋃ g : F, (fun y => g • y) ⁻¹' T := by
      ext y
      simp [U]
    rw [this]
    exact isOpen_iUnion fun g => hT.isOpen.preimage (continuous_const_smul g)
  have hUc : IsClosed U := by
    have : U = Prod.snd '' ((fun q : F × Y => q.1 • q.2) ⁻¹' T) := by
      ext y
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨(g, y), hg, rfl⟩
      · rintro ⟨⟨g, y'⟩, hg, rfl⟩
        exact ⟨g, hg⟩
    rw [this]
    exact ((hT.isClosed.preimage continuous_smul).isCompact.image continuous_snd).isClosed
  refine ⟨U, ⟨hUc, hUo⟩, ?_, ?_, ?_, ?_⟩
  · rintro g z ⟨g', hg'⟩
    refine ⟨g' * g⁻¹, ?_⟩
    rw [mul_smul, inv_smul_smul]
    exact hg'
  · rintro z ⟨g, hg⟩ hz
    have hgz := hΔ g z hz
    rcases hg with hg | hg
    · exact hg (hφ _ hgz)
    · apply hg
      show φ (σ (g • z)) = 0
      rw [hσΔ _ hgz]
      exact hφ _ hgz
  · rintro z ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [← hσF]
    exact hTσ _ hg
  · intro y hy
    by_contra h
    exact hy ⟨1, by rw [one_smul]; exact Or.inl h⟩

theorem exists_symmetric_coboundary_off_closed (hP : ProP p F) (hI : Infinite F) (hV0 : regularCrossedMapsCoboundary p F) (Δ : Set Y)
    (hΔ : ∀ (g : F) y, y ∈ Δ → g • y ∈ Δ) (σ : C(Y, Y)) (hσσ : ∀ y, σ (σ y) = y)
    (hσF : ∀ (g : F) y, σ (g • y) = g • σ y) (hσΔ : ∀ y ∈ Δ, σ y = y)
    (hfree : ∀ (g : F) z, z ∉ Δ → g • z = z → g = 1) (u : F → measureModP p Y) (hu : isCrossedMeasureMap p u)
    (hus : ∀ x φ, u x (LocallyConstant.comap σ φ) = u x φ) :
    ∃ N : measureModP p Y, (∀ φ, N (LocallyConstant.comap σ φ) = N φ) ∧
      ∀ x φ, (∀ y ∈ Δ, φ y = 0) → u x φ = N φ - N (LocallyConstant.comap (smulContinuousMap x) φ) := by
  classical
  let Good : Set Y → Prop := fun U => IsClopen U ∧ (∀ (g : F) z, z ∈ U → g • z ∈ U) ∧
    (∀ z ∈ U, z ∉ Δ) ∧ (∀ z ∈ U, σ z ∈ U)
  let Sol : Set Y → measureModP p Y → Prop := fun U ν => ∀ x φ, (∀ y, y ∉ U → φ y = 0) →
    u x φ = ν φ - ν (LocallyConstant.comap (smulContinuousMap x) φ)
  have hsol : ∀ U, Good U → ∃ ν, Sol U ν := fun U hU =>
    exists_coboundary_on_free_clopen p hV0 U hU.1 hU.2.1 (fun g z hz hgz => hfree g z (hU.2.2.1 z hz) hgz) u hu
  have hunq : ∀ U, Good U → ∀ ν₁ ν₂, Sol U ν₁ → Sol U ν₂ → ∀ φ : locallyConstantModP p Y,
      (∀ y, y ∉ U → φ y = 0) → ν₁ φ = ν₂ φ := fun U hU ν₁ ν₂ h₁ h₂ φ hφ =>
    coboundary_unique_on_free_clopen p hP hI U hU.1 hU.2.1 (fun g z hz hgz => hfree g z (hU.2.2.1 z hz) hgz) u ν₁ ν₂
      h₁ h₂ φ hφ
  have hmono : ∀ U V ν, U ⊆ V → Sol V ν → Sol U ν := fun U V ν hUV h x φ hφ =>
    h x φ (fun y hy => hφ y (fun hu => hy (hUV hu)))
  have hunion : ∀ U V, Good U → Good V → Good (U ∪ V) := by
    rintro U V ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨h1.union h1', ?_, ?_, ?_⟩
    · rintro g z (hz | hz)
      · exact Or.inl (h2 g z hz)
      · exact Or.inr (h2' g z hz)
    · rintro z (hz | hz)
      · exact h3 z hz
      · exact h3' z hz
    · rintro z (hz | hz)
      · exact Or.inl (h4 z hz)
      · exact Or.inr (h4' z hz)
  have hcov : ∀ φ : locallyConstantModP p Y, (∀ y ∈ Δ, φ y = 0) → ∃ U, Good U ∧ ∀ y, y ∉ U → φ y = 0 := by
    intro φ hφ
    obtain ⟨U, h1, h2, h3, h4, h5⟩ := exists_stable_clopen_support_off_closed p Δ hΔ σ hσσ hσF hσΔ φ hφ
    exact ⟨U, ⟨h1, h2, h3, h4⟩, h5⟩
  choose! νU hνU using hsol
  choose! Uof hUof using hcov
  let I : Submodule (ZMod p) (locallyConstantModP p Y) :=
    { carrier := {φ | ∀ y ∈ Δ, φ y = 0}
      add_mem' := fun {a b} ha hb y hy => by
        rw [LocallyConstant.add_apply, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => rfl
      smul_mem' := fun s a ha y hy => by
        rw [LocallyConstant.smul_apply, ha y hy, smul_zero] }
  have hval : ∀ φ : locallyConstantModP p Y, (∀ y ∈ Δ, φ y = 0) → ∀ U ν, Good U → Sol U ν →
      (∀ y, y ∉ U → φ y = 0) → ν φ = νU (Uof φ) φ := by
    intro φ hφ U ν hU hν hφU
    have hV := hunion U (Uof φ) hU (hUof φ hφ).1
    have hVs := hνU _ hV
    have e1 := hunq U hU ν _ hν (hmono _ _ _ Set.subset_union_left hVs) φ hφU
    have e2 := hunq (Uof φ) (hUof φ hφ).1 _ _ (hνU _ (hUof φ hφ).1)
      (hmono _ _ _ Set.subset_union_right hVs) φ (hUof φ hφ).2
    rw [e1, e2]
  let N0 : I →ₗ[ZMod p] ZMod p :=
    { toFun := fun φ => νU (Uof φ.1) φ.1
      map_add' := by
        rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        change ∀ y ∈ Δ, φ y = 0 at hφ
        change ∀ y ∈ Δ, ψ y = 0 at hψ
        have hφψ : ∀ y ∈ Δ, (φ + ψ) y = 0 := fun y hy => by
          rw [LocallyConstant.add_apply, hφ y hy, hψ y hy, add_zero]
        have hV := hunion _ _ (hUof φ hφ).1 (hUof ψ hψ).1
        have hVs := hνU _ hV
        have a1 := hval φ hφ _ _ hV hVs (fun y hy => (hUof φ hφ).2 y (fun h => hy (Or.inl h)))
        have a2 := hval ψ hψ _ _ hV hVs (fun y hy => (hUof ψ hψ).2 y (fun h => hy (Or.inr h)))
        have a3 := hval (φ + ψ) hφψ _ _ hV hVs (fun y hy => by
          rw [LocallyConstant.add_apply, (hUof φ hφ).2 y (fun h => hy (Or.inl h)),
            (hUof ψ hψ).2 y (fun h => hy (Or.inr h)), add_zero])
        show νU (Uof (φ + ψ)) (φ + ψ) = νU (Uof φ) φ + νU (Uof ψ) ψ
        rw [← a1, ← a2, ← a3, map_add]
      map_smul' := by
        rintro s ⟨φ, hφ⟩
        change ∀ y ∈ Δ, φ y = 0 at hφ
        have hsφ : ∀ y ∈ Δ, (s • φ) y = 0 := fun y hy => by
          rw [LocallyConstant.smul_apply, hφ y hy, smul_zero]
        have hV := (hUof φ hφ).1
        have hVs := hνU _ hV
        have a3 := hval (s • φ) hsφ _ _ hV hVs (fun y hy => by
          rw [LocallyConstant.smul_apply, (hUof φ hφ).2 y hy, smul_zero])
        show νU (Uof (s • φ)) (s • φ) = s • νU (Uof φ) φ
        rw [← a3, map_smul] }
  obtain ⟨N, hN⟩ := LinearMap.exists_extend N0
  have hNI : ∀ φ : locallyConstantModP p Y, (hφ : ∀ y ∈ Δ, φ y = 0) → N φ = νU (Uof φ) φ :=
    fun φ hφ => LinearMap.congr_fun hN ⟨φ, hφ⟩
  have hcomapI : ∀ (x : F) (φ : locallyConstantModP p Y), (∀ y ∈ Δ, φ y = 0) →
      ∀ y ∈ Δ, LocallyConstant.comap (smulContinuousMap x) φ y = 0 := by
    intro x φ hφ y hy
    rw [LocallyConstant.coe_comap_apply]
    exact hφ _ (hΔ x y hy)
  refine ⟨N, ?_, ?_⟩
  · intro φ
    let ψ : locallyConstantModP p Y := φ - LocallyConstant.comap σ φ
    have hψ : ∀ y ∈ Δ, ψ y = 0 := by
      intro y hy
      show φ y - φ (σ y) = 0
      rw [hσΔ y hy, sub_self]
    obtain ⟨hU, hψU⟩ := hUof ψ hψ
    set U := Uof ψ with hUdef
    let χ : locallyConstantModP p Y := φ * LocallyConstant.charFn (ZMod p) hU.1
    have hχv : ∀ y, y ∉ U → χ y = 0 := by
      intro y hy
      show φ y * Set.indicator U 1 y = 0
      rw [Set.indicator_of_notMem hy, mul_zero]
    have hσU : ∀ y, y ∉ U → σ y ∉ U := fun y hy h => hy (by simpa [hσσ] using hU.2.2.2 _ h)
    have hχσv : ∀ y, y ∉ U → LocallyConstant.comap σ χ y = 0 := by
      intro y hy
      rw [LocallyConstant.coe_comap_apply]
      exact hχv _ (hσU y hy)
    have hoffΔ : ∀ χ' : locallyConstantModP p Y, (∀ y, y ∉ U → χ' y = 0) → ∀ y ∈ Δ, χ' y = 0 :=
      fun χ' h y hy => h y (fun hyU => hU.2.2.1 y hyU hy)
    have hψχ : ψ = χ - LocallyConstant.comap σ χ := by
      ext y
      by_cases hy : y ∈ U
      · show φ y - φ (σ y) = φ y * Set.indicator U 1 y - φ (σ y) * Set.indicator U 1 (σ y)
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hU.2.2.2 y hy)]
        simp
      · rw [hψU y hy, LocallyConstant.sub_apply, hχv y hy, hχσv y hy, sub_zero]
    let ν := νU U
    have hν : Sol U ν := hνU U hU
    let ν' : measureModP p Y := ν.comp (LocallyConstant.comapₗ (ZMod p) σ)
    have hν' : Sol U ν' := by
      intro x φ' hφ'
      have hφ'σ : ∀ y, y ∉ U → LocallyConstant.comap σ φ' y = 0 := by
        intro y hy
        rw [LocallyConstant.coe_comap_apply]
        exact hφ' _ (hσU y hy)
      rw [← hus x φ', hν x _ hφ'σ]
      have : LocallyConstant.comap (smulContinuousMap x) (LocallyConstant.comap σ φ') =
          LocallyConstant.comap σ (LocallyConstant.comap (smulContinuousMap x) φ') := by
        ext y
        simp only [LocallyConstant.coe_comap_apply]
        show φ' (σ (x • y)) = φ' (x • σ y)
        rw [hσF]
      rw [this]
      rfl
    have b1 : N χ = ν' χ := by
      rw [hNI χ (hoffΔ χ hχv), hval χ (hoffΔ χ hχv) U ν' hU hν' hχv]
    have b2 : N (LocallyConstant.comap σ χ) = ν (LocallyConstant.comap σ χ) := by
      rw [hNI _ (hoffΔ _ hχσv), hval _ (hoffΔ _ hχσv) U ν hU hν hχσv]
    have b3 : N ψ = 0 := by
      rw [hψχ, map_sub, b1, b2, sub_eq_zero]
      rfl
    have b4 : N ψ = N φ - N (LocallyConstant.comap σ φ) := map_sub N _ _
    rw [b4, sub_eq_zero] at b3
    exact b3.symm
  · intro x φ hφ
    obtain ⟨hU, hφU⟩ := hUof φ hφ
    have hxφ : ∀ y, y ∉ Uof φ → LocallyConstant.comap (smulContinuousMap x) φ y = 0 := by
      intro y hy
      rw [LocallyConstant.coe_comap_apply]
      exact hφU _ (smul_not_mem_of_stable _ hU.2.1 x y hy)
    rw [hνU _ hU x φ hφU, hNI φ hφ,
      hNI _ (hcomapI x φ hφ), ← hval _ (hcomapI x φ hφ) _ _ hU (hνU _ hU) hxφ]
end gen
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
