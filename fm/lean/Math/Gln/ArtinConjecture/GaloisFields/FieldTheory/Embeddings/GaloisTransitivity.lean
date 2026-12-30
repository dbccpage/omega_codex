import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceConjugation
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.embConj
open DworkFamily.St

theorem mem_range {K : Type} [Field K] (i i' : Qb →+* K) (x : Qb) : i' x ∈ i.range := by
  let _ : Algebra Qb K := i.toAlgebra
  let _ : Algebra ℚ K := (i.comp (algebraMap ℚ Qb)).toAlgebra
  have _ : IsScalarTower ℚ Qb K := IsScalarTower.of_algebraMap_eq' rfl
  let i'' : Qb →ₐ[ℚ] K :=
    { i' with
      commutes' := fun r => by
        show i' (algebraMap ℚ Qb r) = i (algebraMap ℚ Qb r)
        rw [eq_ratCast (algebraMap ℚ Qb) r, map_ratCast, map_ratCast] }
  have h1 : IsIntegral ℚ (i' x) := (Algebra.IsIntegral.isIntegral (R := ℚ) x).map i''
  have h2 : IsIntegral Qb (i' x) := h1.tower_top
  have h3 := IsAlgClosed.degree_eq_one_of_irreducible Qb (minpoly.irreducible h2)
  exact minpoly.mem_range_of_degree_eq_one Qb _ h3

theorem conj {K : Type} [Field K] (F : Fld) (i i' : Qb →+* K) (hF : ∀ a : F, i' a = i a) :
    ∃ δ ∈ Gal F, ∀ z, i' z = i (δ z) := by
  let e : Qb ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun a b h => i.injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective i⟩
  let g : Qb →+* Qb := (e.symm : i.range →+* Qb).comp (i'.codRestrict i.range (mem_range i i'))
  have hg : ∀ z, i (g z) = i' z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨i' z, mem_range i i' z⟩)
  let ga : Qb →ₐ[ℚ] Qb := g.toRatAlgHom
  let δ : AbsGaloisRat := AlgEquiv.ofBijective ga (Algebra.IsAlgebraic.algHom_bijective ga)
  have hδ : ∀ z, δ z = g z := fun z => rfl
  refine ⟨δ, ?_, fun z => by rw [hδ, hg]⟩
  show δ ∈ IntermediateField.fixingSubgroup F
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  apply i.injective
  rw [hδ, hg]
  exact hF ⟨a, ha⟩

end ArtinGaloisProofs.embConj
