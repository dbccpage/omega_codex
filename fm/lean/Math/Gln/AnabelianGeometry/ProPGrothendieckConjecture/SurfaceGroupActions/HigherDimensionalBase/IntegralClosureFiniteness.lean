import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion Classical
open scoped IntermediateField.algebraAdjoinAdjoin
section
variable {k₀ k Ω : Type} [Field k₀] [Field k] [Field Ω] [Algebra k₀ k] [Algebra k₀ Ω] [Algebra k Ω] [IsScalarTower k₀ k Ω] [Algebra.IsAlgebraic k₀ k] {d : ℕ} {t : Fin d → Ω}
theorem mem_coordinateIntegralClosure_iff_isIntegral (z : Ω) : z ∈ CoordinateIntegralClosure k t ↔ IsIntegral (Algebra.adjoin k₀ (Set.range t)) z := by
  have h1 : Algebra.adjoin k₀ (Set.range t) ≤ (Algebra.adjoin k (Set.range t)).restrictScalars k₀ := Algebra.adjoin_le Algebra.subset_adjoin
  have h2 : ∀ a ∈ Algebra.adjoin k (Set.range t), a ∈ integralClosure (Algebra.adjoin k₀ (Set.range t)) Ω := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin k₀ (Set.range t)))
    | algebraMap r => exact ((Algebra.IsAlgebraic.isAlgebraic (R := k₀) r).isIntegral.algebraMap (B := Ω)).tower_top
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  constructor
  · intro h
    have h : IsIntegral (Algebra.adjoin k (Set.range t)) z := h
    exact isIntegral_trans (A := integralClosure (Algebra.adjoin k₀ (Set.range t)) Ω) z
      (h.map_of_comp_eq ((Algebra.adjoin k (Set.range t)).val.toRingHom.codRestrict _ fun a => h2 a a.2) (RingHom.id Ω) rfl)
  · intro h
    exact h.map_of_comp_eq (T := Algebra.adjoin k (Set.range t)) ((Algebra.adjoin k₀ (Set.range t)).val.toRingHom.codRestrict _ fun a => h1 a.2) (RingHom.id Ω) rfl
theorem exists_finset_span_integral_elements [CharZero k₀] (ht : IsTranscendenceBasis k₀ t) (S : Finset Ω) : ∃ T : Finset Ω,
    (∀ z ∈ T, z ∈ IntermediateField.adjoin k₀ (Set.range t ∪ S) ∧ IsIntegral (Algebra.adjoin k₀ (Set.range t)) z) ∧
    ∀ z ∈ IntermediateField.adjoin k₀ (Set.range t ∪ S), IsIntegral (Algebra.adjoin k₀ (Set.range t)) z → z ∈ Submodule.span (Algebra.adjoin k₀ (Set.range t)) (T : Set Ω) := by
  let A := Algebra.adjoin k₀ (Set.range t)
  let K := IntermediateField.adjoin k₀ (Set.range t)
  let F := IntermediateField.adjoin K (S : Set Ω)
  have hF : ∀ z, z ∈ IntermediateField.adjoin k₀ (Set.range t ∪ S) ↔ z ∈ F := fun z => by
    rw [← IntermediateField.adjoin_adjoin_left]; rfl
  have := ht.isAlgebraic_field
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ ht.1.aevalEquiv.toRingEquiv
  have : UniqueFactorizationMonoid A := ht.1.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : CharZero K := algebraRat.charZero _
  have : IsScalarTower A (integralClosure A F) F := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite A (integralClosure A F) := IsIntegralClosure.finite A K F _
  let v : F →ₐ[A] Ω := F.val.restrictScalars A
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A F)
  let w : integralClosure A F →ₗ[A] Ω := (v.comp (integralClosure A F).val).toLinearMap
  refine ⟨T.image w, fun z hz => ?_, fun z hz hi => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨(hF _).2 a.1.2, IsIntegral.map v a.2⟩
  · rw [Finset.coe_image, ← Submodule.map_span, hT]
    exact ⟨⟨⟨z, (hF z).1 hz⟩, (isIntegral_algHom_iff v Subtype.val_injective).1 hi⟩, trivial, rfl⟩
end
theorem m_bd : InvariantValuesFiniteType := by
  intro p _ Y Z W L _ l
  let _ : Algebra ℚ_[p] W.Ω := ((algebraMap (Qb p) W.Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) W.Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨T, h1, h2⟩ := exists_finset_span_integral_elements ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ_[p] (Qb p)).2 W.tb) W.S
  have hF : ∀ z, z ∈ (algebraMap W.F W.Ω).fieldRange ↔ z ∈ IntermediateField.adjoin ℚ_[p] (Set.range W.t ∪ W.S) := fun z => by
    rw [W.gen, Set.union_comm]; rfl
  refine ⟨T.subtype (· ∈ CoordinateIntegralClosure (Qb p) W.t) ∪ Finset.univ.image (tA (Qb p) W.t), fun a ha => (hF _).2 ?_, fun a ha => ?_⟩
  · rcases Finset.mem_union.1 ha with h | h
    · exact (h1 _ (Finset.mem_subtype.1 h)).1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact IntermediateField.subset_adjoin _ _ (.inl ⟨i, rfl⟩)
  refine Subfield.mem_closure.2 fun N sub => ?_
  let B : Subring W.Ω := (N.toSubring.comap l).map (CoordinateIntegralClosure (Qb p) W.t).val.toRingHom
  have hA : ∀ c ∈ Algebra.adjoin ℚ_[p] (Set.range W.t), c ∈ B := fun c hc => by
    induction hc using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨tA _ _ i, sub (.inl ⟨_, by simp, rfl⟩), rfl⟩
    | algebraMap r => exact ⟨_, sub (.inr ⟨r, rfl⟩), rfl⟩
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  have hB : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ_[p] (Set.range W.t)) (T : Set W.Ω), z ∈ B := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨⟨x, (mem_coordinateIntegralClosure_iff_isIntegral x).2 (h1 x hx).2⟩, sub (.inl ⟨_, by simp [Finset.mem_coe.1 hx], rfl⟩), rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul c x _ a => exact mul_mem (hA c c.2) a
  obtain ⟨b, hb, e⟩ := hB a (h2 _ ((hF _).1 ha) ((mem_coordinateIntegralClosure_iff_isIntegral _).1 a.2))
  rwa [Subtype.ext e] at hb
end ProPGrothendieck.SurfaceActionLimitTower.M
