import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def OpsPMF : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
  ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    (∀ i ≤ B.b + 1, ∃ ψ, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ) ∧
    (∀ i ≤ B.b, ∃ ψ, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ)
def CountOps : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : LevelOperatorChoice W0 f cc πU,
        (IsForm n χ φ → (∀ i < D.β, Module.finrank (Ql B.p) (UnitPartEigenspace o i) = 0) ∧
          ∀ d, IsLevelFixedDimension φ d → Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) = d) ∧
        (¬ IsForm n χ φ → ∀ i ≤ D.β, Module.finrank (Ql B.p) (UnitPartEigenspace o i) = 0)
def CountInN4 : Prop := OpsPMF → CountOps → CountIn
end ArtinGalois.Fam
