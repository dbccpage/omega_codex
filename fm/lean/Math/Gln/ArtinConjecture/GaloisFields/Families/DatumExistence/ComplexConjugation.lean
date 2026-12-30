import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.SignCharacter
set_option autoImplicit false
open NumberField
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
noncomputable section
namespace ArtinGaloisProofs.F0_join

theorem exists_cc : ∃ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c := by
  let φ : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)
  let E : IntermediateField ℚ ℂ := φ.fieldRange
  let e : Qb ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField φ
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have : Normal ℚ E := Normal.of_algEquiv e
  let f : E →ₐ[ℚ] ℂ := ((Complex.conjAe.restrictScalars ℚ : ℂ ≃ₐ[ℚ] ℂ) : ℂ →ₐ[ℚ] ℂ).comp E.val
  let g : E ≃ₐ[ℚ] E := f.restrictNormal' E
  refine ⟨(e.trans g).trans e.symm, φ.toRingHom, fun z => ?_⟩
  have he : ∀ x, ((e x : E) : ℂ) = φ x := fun x => rfl
  have h1 : ∀ y : E, φ (e.symm y) = (y : ℂ) := by
    intro y; rw [← he, AlgEquiv.apply_symm_apply]
  have hg : ∀ y : E, ((g y : E) : ℂ) = star (y : ℂ) := by
    intro y
    have := f.restrictNormal_commutes E y
    exact this
  show φ (e.symm (g (e z))) = star (φ z)
  rw [h1, hg, he]

end ArtinGaloisProofs.F0_join
