import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ArtinTheorem

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open Topology
noncomputable section
set_option linter.style.haveILetI false

variable {M KK G : Type} [Field M] [Field KK] [Algebra M KK] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {af : G →* RingAut KK}

theorem absoluteGalois_surjective_onto_compact_group [CharZero M] (hO : ∀ z : KK, IsOpen {f : G | af f z = z})
    (hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK))
    (hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m)
    {G1 : Type} [Group G1] [TopologicalSpace G1] (q : G →* G1) (hq : Continuous q)
    (hqs : Function.Surjective q) (hk : ∀ f : G, af f = 1 → q f = 1) :
    ∃ (ι : KK →ₐ[M] AlgebraicClosure M) (ρ : (AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M) →* G1),
      Continuous ρ ∧ Function.Surjective ρ ∧
      (∀ γ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M, ∃ f : G, ∀ z : KK, ι (af f z) = γ (ι z)) ∧
      (∀ f : G, ∃ γ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M, ∀ z : KK, ι (af f z) = γ (ι z)) ∧
      (∀ (γ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M) (f : G),
        (∀ z : KK, ι (af f z) = γ (ι z)) → ρ γ = q f) ∧
      ∀ w : AlgebraicClosure M, (∀ γ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M,
        (∀ z : KK, γ (ι z) = ι z) → γ w = w) → ∃ z : KK, ι z = w := by
  have hG : IsGalois M KK := isGalois_of_isOpen_stabiliser hO hF
  haveI : IsSepClosure M (AlgebraicClosure M) := IsSepClosure.of_isAlgClosure_of_perfectField M _
  haveI : IsGalois M (AlgebraicClosure M) := inferInstance
  let ι : KK →ₐ[M] AlgebraicClosure M := IsAlgClosed.lift
  letI : Algebra KK (AlgebraicClosure M) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower M KK (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun m => (ι.commutes m).symm
  let s : (AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M) →* (KK ≃ₐ[M] KK) := AlgEquiv.restrictNormalHom KK
  have hs : ∀ (γ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M) (z : KK), ι (s γ z) = γ (ι z) :=
    fun γ z => AlgEquiv.restrictNormal_commutes γ KK z
  let Φ := actionToAlgEquiv hM
  have hΦ : Function.Surjective Φ := fun δ => by
    obtain ⟨f, hf⟩ := exists_group_element_eq_algEquiv hO hF hM δ
    exact ⟨f, AlgEquiv.ext hf⟩
  have hker : Φ.ker ≤ q.ker := fun f hf => hk f (RingEquiv.ext fun z => by
    have := congrArg (fun e : KK ≃ₐ[M] KK => e z) (MonoidHom.mem_ker.1 hf)
    exact this)
  let q' : (KK ≃ₐ[M] KK) →* G1 := Φ.liftOfRightInverse _ (Function.rightInverse_surjInv hΦ) ⟨q, hker⟩
  have hq' : ∀ f : G, q' (Φ f) = q f := fun f => Φ.liftOfRightInverse_comp_apply _ _ ⟨q, hker⟩ f
  have hd : ∀ (γ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M) (f : G),
      (∀ z : KK, ι (af f z) = γ (ι z)) → q' (s γ) = q f := fun γ f h => by
    rw [← hq']
    congr 1
    exact AlgEquiv.ext fun z => ι.injective ((hs γ z).trans (h z).symm)
  have hc : ∀ f : G, ∃ γ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M, ∀ z : KK, ι (af f z) = γ (ι z) :=
    fun f => ⟨(Φ f).liftNormal (AlgebraicClosure M), fun z => ((Φ f).liftNormal_commutes (AlgebraicClosure M) z).symm⟩
  have hΦc := continuous_actionToAlgEquiv hO hM
  have hqm : IsQuotientMap Φ := hΦc.isClosedMap.isQuotientMap hΦc hΦ
  have e : (⇑q' ∘ ⇑Φ) = ⇑q := funext hq'
  have hq'c : Continuous q' := hqm.continuous_iff.2 (e ▸ hq)
  have hsc : Continuous s := by
    refine continuous_of_continuousAt_one s ?_
    intro U hU
    rw [map_one] at hU
    obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff M KK U).1 hU
    have : FiniteDimensional M (E.map ι) := (IntermediateField.equivMap E ι).toLinearEquiv.finiteDimensional
    refine Filter.mem_map.2 (Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff M (AlgebraicClosure M) _).2
      ⟨E.map ι, this, subset_rfl⟩) fun γ hγ => hsub ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hγ ⊢
    intro x hx
    exact ι.injective ((hs γ x).trans (hγ (ι x) ((IntermediateField.mem_map E).2 ⟨x, hx, rfl⟩)))
  refine ⟨ι, q'.comp s, hq'c.comp hsc, fun g => ?_, fun γ => ?_, hc, fun γ f h => hd γ f h, fun w hw => ?_⟩
  · obtain ⟨f, rfl⟩ := hqs g
    obtain ⟨γ, hγ⟩ := hc f
    exact ⟨γ, hd γ f hγ⟩
  · obtain ⟨f, hf⟩ := exists_group_element_eq_algEquiv hO hF hM (s γ)
    exact ⟨f, fun z => by rw [hf]; exact hs γ z⟩
  · have h1 := InfiniteGalois.fixedField_fixingSubgroup (k := M) ι.fieldRange
    have h2 : w ∈ IntermediateField.fixedField ι.fieldRange.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro γ hγ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
      exact hw γ fun z => hγ _ (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
    rw [h1] at h2
    exact AlgHom.mem_fieldRange.1 h2

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
