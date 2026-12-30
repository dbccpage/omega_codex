import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
def GaloisActsAtLargeLevel : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), OpenId 𝔞 →
  ∃ c0, ∀ cc ≥ c0, OpHyp D c W0 n 𝔞 cc →
  ∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), (∀ u ∈ LevelSubgroup D n cc, ∀ a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K,
      (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → gA D a γ u ∈ LevelSubgroup D n cc) →
    ∃ φ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ
def GaloisActsAtLargeLevelOfInvariance : Prop := GalCore → AdUniqEx → PermUniqEx → GalStab → GaloisInvariantInverseNebentypus → GalVRep → GaloisActsAtLargeLevel
end ArtinGalois.Fam
