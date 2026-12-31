import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealBaseLevel
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B}

lemma open_baseChange_ideal {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (h : OpenId 𝔞) : OpenId (bI D c n 𝔞) := by
  obtain ⟨k, U, hpk, hU⟩ := h
  refine ⟨k, U, ?_, fun x hx => ?_⟩
  · show toLevelZeroQuotient n 𝔞 _ = 0
    rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk 𝔞), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hpk
  · show toLevelZeroQuotient n 𝔞 _ = 0
    rw [toLevelZeroQuotient_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    exact hU x hx

end ArtinGaloisProofs.ResCorCochainOperators
