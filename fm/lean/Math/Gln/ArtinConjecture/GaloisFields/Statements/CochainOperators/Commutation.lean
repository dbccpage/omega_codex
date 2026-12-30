import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.PositiveMonoid
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section fix4
variable {B : Base} (D : Datum B)
def IsInverseNebentypusOnLevel (c : Coef B) (n cc : ℕ) {A : Type} [CommRing A] [Algebra c.O A] (ψ : LevelWeightDiamondAlgebra D c n →+* A)
    (m : (D.F →+* Ql B.p) → ℕ) (ε : FiniteAdelicGL₁₁ D → Aˣ) : Prop :=
  ∀ u ∈ LevelSubgroup D n cc, ∃ o : c.O, (o : Ql B.p) = ∏ᶠ (i : Fac D) (_ : D.LiesAbovePlaceSet₂ D.P i.1.1),
      i.2.1 (lowerBlockDet D (D.N - 1) (atW D i.1.1 u)) ^ ((m i.tau : ℤ) * if Str D i.1.1 then -1 else 1) ∧
    ψ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D u)) * LevelWeightDiamondAlgebra.of D c (logLowerBlockDet D n u)) =
      (((ε u)⁻¹ : Aˣ) : A) * algebraMap c.O A o
def IsLocalOperatorOnDomain (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (w : RamanujanSelberg.Pl D.K)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  (¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w ∧ ((∃ i, 1 ≤ i ∧ i ≤ D.N ∧ IsTop D _ _ w i ψ) ∨ IsInverseCentralHeckeOperator D _ _ w ψ)) ∨
  (D.LiesAbovePlaceSet₂ D.P w ∧ ∃ π, IsUpOperator D _ _ w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ) ∨
  (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w ∧ ((∃ i, IsPositiveDiagonalOperator D _ _ w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨ (∃ i, IsShiftedNegativeDiagonalOperator D _ _ w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
    IsLeviCentralOperator D _ _ w (positiveMonoidAction D c W0 n 𝔞) ψ))
end fix4
section nodes4
variable {B : Base}
def OperatorsAtDistinctPlacesCommute : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (w : RamanujanSelberg.Pl D.K),
  OpHyp D c W0 n 𝔞 cc → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ →
  ((∃ w', w' ≠ w ∧ IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ') ∨ ∃ hh : RamifiedHeckeFunction D c W0, IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ') → ψ ≫ ψ' = ψ' ≫ ψ
def LevelHasTorsionFreeFactor : Prop := ∀ (D : Datum B) (n cc : ℕ) (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w →
  (∀ k ∈ Ucg (D := D) w, ∀ j : ℕ, 0 < j → k ^ j = 1 → k = 1) → HasTorsionFreeLocalFactor (LevelSubgroup D n cc)
end nodes4
end ArtinGalois.Fam
