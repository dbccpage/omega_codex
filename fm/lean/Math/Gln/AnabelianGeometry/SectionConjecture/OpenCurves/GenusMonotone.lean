import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.RegularDifferentials
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places
import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped TensorProduct

theorem genus_mono {k L L' : Type} [Field k] [CharZero k] [Field L] [Field L'] [Algebra k L] [Algebra L L'] [Algebra k L']
    [IsScalarTower k L L'] [Algebra.IsAlgebraic L L'] : genus k L ≤ genus k L' := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : Algebra.FormallyEtale L L' := Algebra.FormallyEtale.of_isSeparable L L'
  have hi : Function.Injective (KaehlerDifferential.map k k L L') := by
    intro x y h
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := L) (B := L') Ω[L⁄k]
    apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k L L').injective
    rw [TensorProduct.mk_apply, TensorProduct.mk_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
      KaehlerDifferential.mapBaseChange_tmul, h]
  let f : Ω[L⁄k] →ₗ[k] Ω[L'⁄k] := (KaehlerDifferential.map k k L L').restrictScalars k
  have hf : Function.Injective f := hi
  have hle : (regular k L).map f ≤ regular k L' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ConstantExtensionPlaces.map_mem_regular (k := k) (k' := k) (L := L) (T := L') hx
  exact (rank_map_eq hf (regular k L)).symm.trans_le (Submodule.rank_mono hle)

theorem adjoin_fixed_eq_top {k F E : Type} [Field k] [CharZero k] [Field F] [Field E] [Algebra F E] [Algebra k E] [IsGalois F E]
    (ι : AlgebraicClosure k →ₐ[k] E) (s : Gal k →ₜ* (E ≃ₐ[F] E)) (hs : ∀ σ a, s σ (ι a) = ι (σ a)) (x : E) :
    ∃ T : Finset E, (∀ y ∈ T, ∀ σ, s σ y = y) ∧ x ∈ IntermediateField.adjoin F (Set.range ι ∪ T) := by
  classical
  have hx : x ∈ IntermediateField.adjoin F (Set.range ι ∪ {y | ∀ σ, s σ y = y}) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin F _), IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    have hc : IsClosed (s.toMonoidHom.range : Set (E ≃ₐ[F] E)) := (isCompact_range s.continuous).isClosed
    obtain ⟨σ, rfl⟩ : g ∈ s.toMonoidHom.range := (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hc⟩).le fun y =>
      hg y.1 (IntermediateField.subset_adjoin _ _ (Or.inr fun σ => y.2 ⟨s σ, σ, rfl⟩))
    obtain rfl : σ = 1 := AlgEquiv.ext fun a => ι.injective
      ((hs σ a).symm.trans (hg _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, rfl⟩))))
    rw [map_one]
    rfl
  obtain ⟨T, hT, hx⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  refine ⟨T.filter fun y => ∀ σ, s σ y = y, fun y hy => (Finset.mem_filter.1 hy).2, IntermediateField.adjoin.mono _ _ _ ?_ hx⟩
  exact fun y hy => (hT hy).imp id fun h => Finset.mem_filter.2 ⟨hy, h⟩

end SectionsAndComplements.FunctionField₂
