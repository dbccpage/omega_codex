import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.RestrictionCorestriction
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
def ResCorOfGaloisPermutation : Prop := OpsIn2 → GalStabIn → PermUniqEx → ResCor
def GaloisConjugationOfOperators : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)),
  IsOpenLevelIdeal n 𝔞 → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc →
  ∀ (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶
      FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))),
    (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w)) →
    (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) →
    (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) →
  ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) φ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ →
  ∃ σ : Equiv.Perm (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ⊕
      (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)))),
    (∀ u, (σ u).isLeft = u.isLeft) ∧ ∀ u, ∃ s : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ,
      galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ Sum.elim (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) (σ u) =
        (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • (Sum.elim (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) u ≫
          galMapI D c W0 n 𝔞 cc γ hγ' φ)
def DirectSummandOfUniformizers : Prop := OpsIn2 → GalStabIn → OpenFin → UOperatorUniformizerChange → GaloisConjugationOfOperators → ResCor → IdempotentSandwichIdentity → LevelZeroDirectSummand
end ArtinGalois.Fam
