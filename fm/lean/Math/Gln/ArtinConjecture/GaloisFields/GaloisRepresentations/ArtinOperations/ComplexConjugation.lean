import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.FiniteOrderMatrices
set_option autoImplicit false
open Polynomial NumberField
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)

theorem range_le {L : Type} [Field L] [CharZero L] (i i' : Qb →+* L) : i'.range ≤ i.range := by
  letI : Algebra ℚ L := DivisionRing.toRatAlgebra
  rintro _ ⟨x, rfl⟩
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp := minpoly.ne_zero hx
  have hmem : i' x ∈ (minpoly ℚ x).rootSet L := by
    rw [mem_rootSet]
    refine ⟨hp, ?_⟩
    have := aeval_algHom_apply i'.toRatAlgHom x (minpoly ℚ x)
    rw [minpoly.aeval, map_zero] at this
    exact this
  rw [← Splits.image_rootSet (IsAlgClosed.splits _) i.toRatAlgHom] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  exact ⟨y, hy⟩

theorem exists_lift {L : Type} [Field L] [CharZero L] (i i' : Qb →+* L) : ∃ g : AbsGaloisRat, ∀ x, i (g x) = i' x := by
  have hle := range_le i i'
  let e : Qb ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun a b h => i.injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective i⟩
  let f : Qb →+* Qb := e.symm.toRingHom.comp (i'.codRestrict i.range fun x => hle ⟨x, rfl⟩)
  have hf : ∀ x, i (f x) = i' x := by
    intro x
    have : e (f x) = i'.codRestrict i.range (fun x => hle ⟨x, rfl⟩) x := by simp [f]
    exact congrArg Subtype.val this
  let fa : Qb →ₐ[ℚ] Qb := f.toRatAlgHom
  refine ⟨AlgEquiv.ofBijective fa (Algebra.IsAlgebraic.algHom_bijective fa), fun x => ?_⟩
  exact hf x

theorem mem_gal {F : Fld} (g : AbsGaloisRat) : g ∈ Gal F ↔ ∀ a : F, g a = a := by
  show g ∈ IntermediateField.fixingSubgroup F ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h a => h a a.2, fun h x hx => h ⟨x, hx⟩⟩

theorem gal_mono {F K : Fld} (h : F ≤ K) {g : AbsGaloisRat} (hg : g ∈ Gal K) : g ∈ Gal F :=
  (mem_gal g).2 fun a => (mem_gal g).1 hg ⟨a, h a.2⟩

theorem exists_cc (F : Fld) [NumberField F] (v : InfinitePlace F) (hv : v.IsReal) :
    ∃ (c : AbsGaloisRat) (j : Qb →+* ℂ), c ∈ Gal F ∧ (∀ z, j (c z) = star (j z)) ∧
      v = InfinitePlace.mk (j.comp (algebraMap F Qb)) := by
  letI : Algebra F ℂ := v.embedding.toAlgebra
  let j0 : Qb →ₐ[F] ℂ := IsAlgClosed.lift
  let j : Qb →+* ℂ := j0.toRingHom
  have hj : j.comp (algebraMap F Qb) = v.embedding := by
    rw [← RingHom.algebraMap_toAlgebra v.embedding]; exact j0.comp_algebraMap
  obtain ⟨c, hc⟩ := exists_lift j ((starRingEnd ℂ).comp j)
  have hr : ∀ a : F, star (v.embedding a) = v.embedding a := fun a =>
    RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)) a
  refine ⟨c, j, (mem_gal c).2 fun a => j.injective ?_, fun z => hc z, ?_⟩
  · have h1 : j (a : Qb) = v.embedding a := RingHom.congr_fun hj a
    rw [hc, RingHom.comp_apply, h1]; exact hr a
  · rw [hj, InfinitePlace.mk_embedding]

end ArtinGaloisProofs.ArtinFamilyOperations
