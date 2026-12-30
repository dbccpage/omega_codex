import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.Commutation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open CategoryTheory
def UpOperatorsCommuteForUniformisers : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (w : RamanujanSelberg.Pl D.K)
  (π π' : w.adicCompletion D.K), OpHyp D c W0 n 𝔞 cc → D.LiesAbovePlaceSet₂ D.P w →
  IsUpOperator D _ _ w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ → IsUpOperator D _ _ w π' (normalizedActionOnCoefficients D c W0 n 𝔞 w π') ψ' → ψ ≫ ψ' = ψ' ≫ ψ
end ArtinGalois.Fam
