import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.EquationCount
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.JacobianCriterion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness Module

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

variable (O : Type) [CommRing O] [IsScal p O]

def TanAt (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (𝔭 : Ideal (𝕃 O F n)) [𝔭.IsPrime]
    (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) : Prop :=
  ∀ (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z)
    (π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) →+* 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠),
    (∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x) →
    (∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (Ser.X O (var i).1)) →
    finrank (FractionRing (𝕃 O F n ⧸ 𝔭))
      (Submodule.span (FractionRing (𝕃 O F n ⧸ 𝔭)) (tanVecs ((Ideal.Quotient.factor hcl).comp π) (RingHom.ker π)))
      + nPos (n := n) 𝔠 Z ≤ a

def TanGoal : Prop :=
  ∀ (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (_ : 𝔠.Valid n) (_ : F.F1) (Z : WildPrime F → Set ℕ)
    (_ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) (𝔭 : Ideal (𝕃 O F n)) [𝔭.IsPrime] (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (_ : (uL O F n).Avoids O 1 𝔭) (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)),
    TanAt O L 𝔠 Z 𝔭 hcl hle

end ArtinAllFieldsProofs.ErasingExistenceDerivation
