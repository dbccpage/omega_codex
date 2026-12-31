import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.FiniteOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open Polynomial Topology
noncomputable section

variable {M KK G : Type} [Field M] [Field KK] [Algebra M KK] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {af : G →* RingAut KK}

def actionToAlgEquiv (hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m) : G →* (KK ≃ₐ[M] KK) where
  toFun f := AlgEquiv.ofRingEquiv (f := af f) (hM f)
  map_one' := AlgEquiv.ext fun z => ringAutAction_one_apply af z
  map_mul' f g := AlgEquiv.ext fun z => ringAutAction_mul_apply₂ af f g z

theorem actionToAlgEquiv_apply (hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m) (f : G) (z : KK) :
    actionToAlgEquiv hM f z = af f z := rfl

theorem continuous_actionToAlgEquiv (hO : ∀ z : KK, IsOpen {f : G | af f z = z})
    (hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m) : Continuous (actionToAlgEquiv hM) := by
  refine continuous_of_continuousAt_one (actionToAlgEquiv hM) ?_
  intro s hs
  rw [map_one] at hs
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff M KK s).1 hs
  let b := Module.finBasis M E
  have hopen : IsOpen {f : G | ∀ i, af f (b i) = b i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hO (b i)
  refine Filter.mem_map.2 (Filter.mem_of_superset (hopen.mem_nhds fun i => ringAutAction_one_apply af _) fun f hf => hsub ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := b.ext (f₁ := (actionToAlgEquiv hM f).toAlgHom.toLinearMap.comp E.val.toLinearMap) (f₂ := E.val.toLinearMap)
    fun i => hf i
  exact LinearMap.congr_fun h ⟨x, hx⟩

theorem exists_group_element_eq_algEquiv (hO : ∀ z : KK, IsOpen {f : G | af f z = z})
    (hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK))
    (hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m) (δ : KK ≃ₐ[M] KK) :
    ∃ f : G, ∀ z : KK, af f z = δ z := by
  have := isGalois_of_isOpen_stabiliser hO hF
  have hc : IsClosed (Set.range (actionToAlgEquiv hM)) := (isCompact_range (continuous_actionToAlgEquiv hO hM)).isClosed
  let H : ClosedSubgroup (KK ≃ₐ[M] KK) := ⟨(actionToAlgEquiv hM).range, by
    show IsClosed ((actionToAlgEquiv hM).range : Set (KK ≃ₐ[M] KK)); rw [MonoidHom.coe_range]; exact hc⟩
  have hb : IntermediateField.fixedField H.1 = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    rw [IntermediateField.mem_fixedField_iff] at hx
    exact IntermediateField.mem_bot.2 (hF x fun f => hx _ ⟨f, rfl⟩)
  have h := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hb, IntermediateField.fixingSubgroup_bot] at h
  have hδ : δ ∈ H.1 := h ▸ Subgroup.mem_top δ
  obtain ⟨f, hf⟩ := hδ
  exact ⟨f, fun z => by rw [← hf]; rfl⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
