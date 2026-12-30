import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def OpsPMF2 : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
  IsOfFinOrder χ.μ → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
  ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    (∀ i ≤ B.b + 1, ∃ ψ, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ) ∧
    (∀ i ≤ B.b, ∃ ψ, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ)
def CountInN5 : Prop := OpsPMF2 → CountOps → CountIn
end ArtinGalois.Fam
