import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockReduction.Splitting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.EquationCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalBlockLemma
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness

section gen
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}
variable (O : Type) [CommRing O] [IsScal p O]

def ExistHalfI (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (Ib It 𝔭 : Ideal (𝕃 O F n))
    (hle : Ib ≤ It.comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) : Prop :=
  ∀ (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z)
    (π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ Ib) →+* 𝕃 O F n ⧸ It),
    (∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap It ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x) →
    (∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk It (Ser.X O (var i).1)) →
    ∃ (c : ℕ) (e : Fin c → MvPowerSeries (Fin a) (𝕃 O F n ⧸ Ib))
      (d : Fin c → Derivation (𝕃 O F n ⧸ Ib) (MvPowerSeries (Fin a) (𝕃 O F n ⧸ Ib))
        (MvPowerSeries (Fin a) (𝕃 O F n ⧸ Ib))),
      (∀ j, π (e j) = 0) ∧
      RingHom.ker π ≤ sat (Ideal.span (Set.range e)) (Ideal.comap π (𝔭.map (Ideal.Quotient.mk It))) ∧
      π (Matrix.of fun i k => d i (e k)).det ∉ 𝔭.map (Ideal.Quotient.mk It)

theorem existHalf_eq (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (𝔭 : Ideal (𝕃 O F n))
    (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) :
    ExistHalf O L 𝔠 Z 𝔭 hle = ExistHalfI O L 𝔠 Z (conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) (conditionLocalIdeal O 𝔠) 𝔭 hle := rfl

def CountAtI (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (Ib It 𝔭 : Ideal (𝕃 O F n))
    (hle : Ib ≤ It.comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) : Prop :=
  ∀ (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z)
    (π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ Ib) →+* 𝕃 O F n ⧸ It),
    (∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap It ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x) →
    (∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk It (Ser.X O (var i).1)) →
    ∃ (c : ℕ) (e : Fin c → MvPowerSeries (Fin a) (𝕃 O F n ⧸ Ib)),
      c ≤ ArtinAllFieldsProofs.ErasingExistenceDerivation.nPos (n := n) 𝔠 Z ∧ (∀ j, π (e j) = 0) ∧
      RingHom.ker π ≤ sat (Ideal.span (Set.range e)) (Ideal.comap π (𝔭.map (Ideal.Quotient.mk It)))

theorem countAt_eq (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (𝔭 : Ideal (𝕃 O F n))
    (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) :
    ArtinAllFieldsProofs.ErasingExistenceDerivation.CountAt O L 𝔠 Z 𝔭 hle = CountAtI O L 𝔠 Z (conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) (conditionLocalIdeal O 𝔠) 𝔭 hle := rfl
end gen

def BlockGoal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (n b : ℕ), b + 2 * D.b ≤ n →
    ∀ (L : ∀ v : WildPrime D.K, LocBasis v.1) (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n)), ArtinAllFieldsProofs.LocalBlockTriangular.Pt O D n b Zt 𝔮 →
    ∀ (hle : ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt ≤
        (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O)),
    ExistHalfI O L (blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt)
      (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) 𝔮 hle

def BlockCountGoal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (n b : ℕ), b + 2 * D.b ≤ n →
    ∀ (L : ∀ v : WildPrime D.K, LocBasis v.1) (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n)), ArtinAllFieldsProofs.LocalBlockTriangular.Pt O D n b Zt 𝔮 →
    ∀ (hle : ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt ≤
        (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O)),
    CountAtI O L (blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt)
      (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) 𝔮 hle

end ArtinAllFieldsProofs.LocalBlockLemma
