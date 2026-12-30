import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.Commutation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
def SphericalHeckeOperatorsCommute : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (w : RamanujanSelberg.Pl D.K),
  OpHyp D c W0 n 𝔞 cc → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w →
  (∀ i j, 1 ≤ i → i ≤ D.N → 1 ≤ j → j ≤ D.N → IsTop D _ _ w i ψ → IsTop D _ _ w j ψ' → ψ ≫ ψ' = ψ' ≫ ψ) ∧
  (IsTop D _ _ w D.N ψ → IsInverseCentralHeckeOperator D _ _ w ψ' → ψ ≫ ψ' = 𝟙 _ ∧ ψ' ≫ ψ = 𝟙 _) ∧
  (∀ i, 1 ≤ i → i ≤ D.N → IsTop D _ _ w i ψ → IsInverseCentralHeckeOperator D _ _ w ψ' → ψ ≫ ψ' = ψ' ≫ ψ)
def IsPositiveOperatorAt {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (w : RamanujanSelberg.Pl D.K)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  (∃ i, IsPositiveDiagonalOperator D _ _ w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨ (∃ i, IsShiftedNegativeDiagonalOperator D _ _ w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
    IsLeviCentralOperator D _ _ w (positiveMonoidAction D c W0 n 𝔞) ψ
def PositiveOperatorsCommute : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (w : RamanujanSelberg.Pl D.K),
  OpHyp D c W0 n 𝔞 cc → D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → IsPositiveOperatorAt D c W0 n 𝔞 cc w ψ → IsPositiveOperatorAt D c W0 n 𝔞 cc w ψ' → ψ ≫ ψ' = ψ' ≫ ψ
end ArtinGalois.Fam
