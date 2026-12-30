import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.RestrictionToConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve

noncomputable section
namespace ProPGrothendieck
open IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω]

theorem continuous_restrictToConstants₂ : Continuous (restrictToConstants L) := by
  classical
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact ⟨S.image Subtype.val, fun s hs => hS _ fun x hx => Subtype.ext (hs _ (Finset.mem_image_of_mem _ hx))⟩

variable [CharZero K] [IsAlgClosed Ω]

theorem isGalois_curveField_algClosure : IsGalois L Ω :=
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  @IsAlgClosure.isGalois L Ω _ _ _ ⟨inferInstance, inferInstance⟩ _

theorem isClosed_map_restrictToConstants (U : Subgroup (Ω ≃ₐ[L] Ω)) (hU : IsClosed (U : Set (Ω ≃ₐ[L] Ω))) :
    IsClosed (U.map (restrictToConstants L) : Set (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)) := by
  have := isGalois_curveField_algClosure L
  exact (hU.isCompact.image (continuous_restrictToConstants₂ L)).isClosed

theorem restrictToConstants_surjective₂ (hb : algebraicClosure K L = ⊥) : Function.Surjective (restrictToConstants L) := by
  have := isGalois_curveField_algClosure L
  have h := InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_map_restrictToConstants L ⊤ isClosed_univ⟩
  intro σ
  have : σ ∈ (⊤ : Subgroup _).map (restrictToConstants L) := by
    refine h.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
    rw [IntermediateField.mem_fixedField_iff] at hx
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (x : Ω)).2 fun s =>
      congrArg Subtype.val (hx _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_top s)))
    have hy' : y ∈ algebraicClosure K L := (map_mem_algebraicClosure_iff L.val).1 (by
      rw [show L.val y = x from hy]; exact x.2)
    obtain ⟨c, rfl⟩ := mem_bot.1 (hb ▸ hy')
    obtain rfl : x = algebraMap K _ c := Subtype.ext hy.symm
    exact σ.commutes c
  obtain ⟨s, -, hs⟩ := this
  exact ⟨s, hs⟩

theorem exists_finset_lift_constants_mem_openSubgroup (hb : algebraicClosure K L = ⊥) (U : OpenSubgroup (Ω ≃ₐ[L] Ω)) :
    ∃ c : Finset (algebraicClosure K Ω), ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω,
      (∀ x ∈ c, σ x = x) → ∃ s ∈ U, ∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω) := by
  have := isGalois_curveField_algClosure L
  have h1 : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.toSubgroup.map (restrictToConstants L)).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero h1.1 (Subgroup.index_map_dvd _ (restrictToConstants_surjective₂ L hb))⟩
  have h2 := (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_map_restrictToConstants L _ U.isClosed)).mem_nhds (one_mem _)
  obtain ⟨c, hc⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 h2
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hc σ hσ
  exact ⟨s, hs, fun _ => rfl⟩

theorem restrictionToConstantsOpenSurjective_holds : RestrictionToConstantsOpenSurjective := by
  intro K Ω _ _ _ _ _ _ _ L C ⟨_, _, hb, ha, _⟩
  refine ⟨isGalois_curveField_algClosure L, FinitelyGeneratedFields.isClosed_geometricGroup L, FinitelyGeneratedFields.geometricGroup_normal L, fun σ => ?_, exists_finset_lift_constants_mem_openSubgroup L hb⟩
  obtain ⟨s, rfl⟩ := restrictToConstants_surjective₂ L hb σ
  exact ⟨s, fun _ => rfl⟩

end ProPGrothendieck
