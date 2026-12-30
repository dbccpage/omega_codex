import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.ExistenceStatement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

def nPos (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) : ℕ :=
  Nat.card {x : WildPrime F × Fin (n + 1) × Fin (n + 1) // FreeErased 𝔠 Z x.1 x.2.1 x.2.2}

variable (O : Type) [CommRing O] [IsScal p O]

def CountAt (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (𝔭 : Ideal (𝕃 O F n))
    (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) : Prop :=
  ∀ (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z)
    (π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) →+* 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠),
    (∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap (conditionLocalIdeal O 𝔠) ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x) →
    (∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (Ser.X O (var i).1)) →
    ∃ (c : ℕ) (e : Fin c → MvPowerSeries (Fin a) (𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z })),
      c ≤ nPos (n := n) 𝔠 Z ∧ (∀ j, π (e j) = 0) ∧
      RingHom.ker π ≤ sat (Ideal.span (Set.range e)) (Ideal.comap π (𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))))

def CountGoal : Prop :=
  ∀ (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (_ : 𝔠.Valid n) (_ : F.F1) (Z : WildPrime F → Set ℕ)
    (_ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) (𝔭 : Ideal (𝕃 O F n)) (_ : 𝔭.IsPrime) (_ : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (_ : (uL O F n).Avoids O 1 𝔭) (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)),
    CountAt O L 𝔠 Z 𝔭 hle

def Sym (𝔠 : Cond F) : Prop :=
  ∀ v ∈ 𝔠.tie, ∀ i k : ℕ, i ≤ n / 2 → k ≤ n / 2 → Across (𝔠.cut v) (n / 2 + 1 + i) (n / 2 + 1 + k) → Across (𝔠.cut v) i k

def CountGoalSym : Prop :=
  ∀ (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (_ : 𝔠.Valid n) (_ : Sym (n := n) 𝔠) (_ : F.F1) (Z : WildPrime F → Set ℕ)
    (_ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) (𝔭 : Ideal (𝕃 O F n)) (_ : 𝔭.IsPrime) (_ : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (_ : (uL O F n).Avoids O 1 𝔭) (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)),
    CountAt O L 𝔠 Z 𝔭 hle

def SymGoal : Prop :=
  ∀ (𝔠 : Cond F), 𝔠.Valid n → ∃ 𝔠s : Cond F, 𝔠s.Valid n ∧ 𝔠s.tie = 𝔠.tie ∧ Sym (n := n) 𝔠s ∧
    conditionLocalIdeal O (n := n) 𝔠s = conditionLocalIdeal O 𝔠 ∧
    ∀ Z : WildPrime F → Set ℕ, conditionLocalIdeal O (n := n) { 𝔠s with cut := 𝔠s.cut ⊔ Z } = conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }

end ArtinAllFieldsProofs.ErasingExistenceDerivation
