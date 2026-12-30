import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise

theorem ae_two {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (c : Ω ≃+* Ω)
    (hc : IsComplexConjugationOn (⊥ : IntermediateField K Ω) c) (w w' : Ideal (𝓞 Ω)) [w.IsMaximal] [w'.IsMaximal]
    (h : (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) =
      (w'.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K))) :
    ∃ g : Ω ≃ₐ[K] Ω, g • w = w' ∨ g • w = w'.comap (RingOfIntegers.mapRingEquiv c) := by
  have := gal_int K Ω
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hm := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w
  have key : ((w.comap (algebraMap (𝓞 K) (𝓞 Ω)) : Ideal _) : Set (𝓞 K)) ⊆ (w'.comap (algebraMap (𝓞 K) (𝓞 Ω)) : Ideal _) ∪
      ((w'.comap (RingOfIntegers.mapRingEquiv c)).comap (algebraMap (𝓞 K) (𝓞 Ω)) : Ideal _) := by
    intro x hx
    have hb : algebraMap K Ω x ∈ (⊥ : IntermediateField K Ω) := IntermediateField.algebraMap_mem _ _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 (hc.2.1 _ hb)
    have hyi : IsIntegral ℤ y := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective).1
      (hy ▸ (RingOfIntegers.mapRingEquiv c (algebraMap (𝓞 K) (𝓞 Ω) x)).isIntegral_coe)
    have hr : (x : K) * y ∈ maximalRealSubfield K := fun φ => by
      have := hc.2.2.1 (ComplexEmbedding.lift Ω φ) _ hb
      rw [← hy, ComplexEmbedding.lift_algebraMap_apply, ComplexEmbedding.lift_algebraMap_apply] at this
      rw [map_mul, this]
      simp [mul_comm]
    let z : 𝓞 (maximalRealSubfield K) := ⟨⟨_, hr⟩, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (maximalRealSubfield K) K).injective).1
      (x.isIntegral_coe.mul hyi)⟩
    have hz : algebraMap _ (𝓞 K) z = x * ⟨y, hyi⟩ := RingOfIntegers.ext rfl
    have h1 : z ∈ (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) := by
      rw [Ideal.mem_comap, hz]
      exact Ideal.mul_mem_right _ _ hx
    rw [h, Ideal.mem_comap, hz] at h1
    refine (Ideal.IsPrime.mem_or_mem inferInstance h1).imp id fun h2 => ?_
    have : RingOfIntegers.mapRingEquiv c (algebraMap (𝓞 K) (𝓞 Ω) x) = algebraMap (𝓞 K) (𝓞 Ω) ⟨y, hyi⟩ := RingOfIntegers.ext hy.symm
    change RingOfIntegers.mapRingEquiv c (algebraMap (𝓞 K) (𝓞 Ω) x) ∈ w'
    rw [this]
    exact h2
  rcases Ideal.subset_union.1 key with h1 | h1
  · obtain ⟨g, hg⟩ := gal_trans K Ω w w' (hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h1)
    exact ⟨g, .inl hg.symm⟩
  · obtain ⟨g, hg⟩ := gal_trans K Ω w _ (hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h1)
    exact ⟨g, .inr hg.symm⟩

theorem thAE : CocycleExtensionPair → ExtensionPairSecondProperty → CyclotomicArithmeticCondition → LocalSubgroupFamilyLemma → LocalCocycleLemma → IntermediateFieldCocycleProperty → PadicCocycleFieldProperty → NumberFieldExtensionPair := by
  intro hGE hTR hAR hNR hWA hCC hWM p _ K Ω _ _ _ _ _ P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ n s M M' l S J w₀ α hl hS hα h
  have := isProfiniteGroup_galoisGroup K Ω
  have := gal_int K Ω
  have hA := hAR p K Ω
  let r : S × (Ω ≃ₐ[K] Ω) → Ideal (𝓞 Ω) := fun i => i.2 • i.1.1
  let J' : S × (Ω ≃ₐ[K] Ω) → Subgroup (Ω ≃ₐ[K] Ω) := fun i => (J i.1).map (MulAut.conj i.2).toMonoidHom
  have hr : ∀ i, (r i).IsMaximal ∧ (p : 𝓞 Ω) ∈ r i ∧ (J' i).relIndex ((r i).inertia (Ω ≃ₐ[K] Ω)) ≠ 0 := by
    rintro ⟨w, g⟩
    obtain ⟨h1, h2, h3, -⟩ := hS w
    refine ⟨?_, ?_, ?_⟩
    · exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 Ω) g)
    · change _ ∈ g • w.1
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      rwa [← map_natCast (MulSemiringAction.toRingHom _ (𝓞 Ω) g⁻¹) p] at h2
    · change Subgroup.relIndex _ ((g • w.1).inertia _) ≠ 0
      rwa [gal_inertia, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
  suffices ∃ U : Subgroup (Ω ≃ₐ[K] Ω), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧ U ≤ s.ker.topologicalClosure ∧
      LocallyBoundingCocyclesVanish ((cy p K Ω).comp U.subtype) fun w => (J' w).subgroupOf U by
    obtain ⟨U, h1, h2, h3⟩ := this
    refine hGE p _ P E P' E' n _ s M M' l _ J' (w₀, 1) α U hl hA.1 h1 h2 h3 (fun i => ?_) ?_
    · obtain ⟨β, hβ⟩ := (hS i.1).2.2.2
      exact (hTR p _ P E P' E' n _ s M M' l _).2 hl β i.2 hβ
    · have : J' (w₀, 1) = J w₀ := by ext; simp [J']
      rwa [this]
  rcases h with h | ⟨⟨F, _, _, hF⟩, h⟩
  · have h1 : ArithmeticCharacterCondition (cy p K Ω) fun i => (r i).inertia (Ω ≃ₐ[K] Ω) := by
      refine ⟨hA.1, fun i => hA.2.1 ⟨r i, (hr i).1, (hr i).2.1⟩, fun U ψ h1 h2 => hA.2.2 U ψ h1 ?_⟩
      rintro ⟨w, hw, hp⟩
      obtain ⟨w', hw', e⟩ := h (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w)
        (by simpa [Ideal.mem_comap] using hp)
      have : w'.IsMaximal := (hS ⟨w', hw'⟩).1
      obtain ⟨g, rfl⟩ := gal_trans K Ω w' w e
      exact h2 (⟨w', hw'⟩, g)
    have : s.ker.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le s.ker.le_topologicalClosure
    have ho := Subgroup.isOpen_of_isClosed_of_finiteIndex _ s.ker.isClosed_topologicalClosure
    exact ⟨_, ho, le_rfl, hWA p _ _ _ _ ((hNR p _ _ _ _ ((hNR p _ _ _ _ h1).2 J' fun i => (hr i).2.2)).1 _ ho)⟩
  · obtain ⟨c, hc, hc'⟩ := (hCC K Ω F).1
    have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ _ _
    refine ⟨_, F.fixingSubgroup_isOpen, hF.trans s.ker.le_topologicalClosure, hWM p K Ω F c _ r J' hc hr fun w hw hp => ?_⟩
    have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w
    obtain ⟨w', hw', e⟩ := h _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (w.comap (algebraMap (𝓞 K) (𝓞 Ω))))
      (by simpa [Ideal.mem_comap] using hp)
    have : w'.IsMaximal := (hS ⟨w', hw'⟩).1
    obtain ⟨g, hg⟩ := ae_two c hc' w' w e
    exact ⟨(⟨w', hw'⟩, g), hg⟩
end ProPGrothendieck.MeasureValuedCocycles
