import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.SignCharacter
set_option autoImplicit false
open NumberField
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
noncomputable section
namespace ArtinGaloisProofs.F0_join

theorem coe_alg (A : Fld) (x : 𝓞 A) : ((algebraMap (𝓞 A) Zb x : Zb) : Qb) = ((x : A) : Qb) := by
  rfl

theorem samePl_mono {A B : Fld} (h : A ≤ B) {P Q : Ideal Zb} (hs : ArtinGalois.Data.LieOverSamePlace B P Q) : ArtinGalois.Data.LieOverSamePlace A P Q := by
  unfold ArtinGalois.Data.LieOverSamePlace at *
  ext x
  let y : 𝓞 B := RingOfIntegers.mapAlgHom (IntermediateField.inclusion h) x
  have hy : algebraMap (𝓞 B) Zb y = algebraMap (𝓞 A) Zb x := by
    apply RingOfIntegers.ext
    rw [coe_alg, coe_alg]
    rfl
  have := congrArg (fun I : Ideal (𝓞 B) => y ∈ I) hs
  simp only [Ideal.under, Ideal.mem_comap, hy] at this ⊢
  exact Iff.of_eq this

end ArtinGaloisProofs.F0_join
