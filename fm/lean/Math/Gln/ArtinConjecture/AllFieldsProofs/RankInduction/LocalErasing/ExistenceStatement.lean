import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.ErasingSubstitution
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.Surjection
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.RatioCocycles

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalErasingSmoothness
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

def FreeErased (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (v : WildPrime F) (i k : Fin (n + 1)) : Prop :=
  i ≠ k ∧ Across (Z v) i k ∧ ¬ Across (𝔠.cut v) i k ∧ ¬ Out (up v.1) i k ∧ (v ∈ 𝔠.tie → i.1 ≤ n / 2 ∧ k.1 ≤ n / 2)

def erasedVars (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) : Set (LCo F n) :=
  {a | ∃ v g i k, a = LCo.c v g (ElementCoordinate.y i k) ∧ FreeErased 𝔠 Z v i k ∧ (g = (L v).s ∨ ∃ j, g = (L v).g j)}

variable (O : Type) [CommRing O] [IsScal p O]

def conditionLocalIdeal (𝔠 : Cond F) : Ideal (𝕃 O F n) := locs O F n ⊔ 𝔠.ideal O (uL O F n)

def ExistHalf (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (𝔭 : Ideal (𝕃 O F n))
    (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) : Prop :=
  ∀ (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z)
    (π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) →+* 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠),
    (∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x) →
    (∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (Ser.X O (var i).1)) →
    ∃ (c : ℕ) (e : Fin c → MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }))
      (d : Fin c → Derivation (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z })
        (MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }))
        (MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }))),
      (∀ j, π (e j) = 0) ∧
      RingHom.ker π ≤ sat (Ideal.span (Set.range e)) (Ideal.comap π (𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠)))) ∧
      π (Matrix.of fun i k => d i (e k)).det ∉ 𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))

def ExistHalfGoal : Prop :=
  ∀ (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (_ : 𝔠.Valid n) (_ : F.F1) (Z : WildPrime F → Set ℕ)
    (_ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) (𝔭 : Ideal (𝕃 O F n)) (_ : 𝔭.IsPrime) (_ : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (_ : (uL O F n).Avoids O 1 𝔭) (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)),
    ExistHalf O L 𝔠 Z 𝔭 hle

end ArtinAllFieldsProofs.LocalErasingSmoothness
