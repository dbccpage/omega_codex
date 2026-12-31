import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelLoweringOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def LevIncl : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D)
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∀ cc, OpHyp D c W0 n 𝔞 cc → OpHyp D c W0 n 𝔞 (cc + 1) →
  ∀ ψT ψU ψP ψM, HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM →
  ∀ ψT' ψU' ψP' ψM', HasOperatorPropertiesAt W0 πU 𝔞 (cc + 1) ψT' ψU' ψP' ψM' →
  ∃ (ι : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)) (ρ : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 cc)
    (l l' : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}),
    ι ≫ ρ = l.foldr (fun w g => ψU w ≫ g) (𝟙 _) ∧ ρ ≫ ι = l'.foldr (fun w g => ψU' w ≫ g) (𝟙 _) ∧
    (∀ w i, ψT w i ≫ ι = ι ≫ ψT' w i ∧ ψT' w i ≫ ρ = ρ ≫ ψT w i) ∧
    (∀ w, ψU w ≫ ι = ι ≫ ψU' w ∧ ψU' w ≫ ρ = ρ ≫ ψU w) ∧
    (∀ w i, i ≤ B.b + 1 → ψP w i ≫ ι = ι ≫ ψP' w i ∧ ψP' w i ≫ ρ = ρ ≫ ψP w i) ∧
    (∀ w i, i ≤ B.b → ψM w i ≫ ι = ι ≫ ψM' w i ∧ ψM' w i ≫ ρ = ρ ≫ ψM w i)

def FinCc : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∀ cc, OpHyp D c W0 n 𝔞 cc →
  ∀ i, Finite ((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).homology i)

def UCommP : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D)
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), OpHyp D c W0 n 𝔞 cc →
  ∀ ψT ψU ψP ψM, HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM →
    (∀ w w', ψU w ≫ ψU w' = ψU w' ≫ ψU w) ∧
    (∀ w w' i, i ≤ B.b + 1 → ψU w ≫ ψP w' i = ψP w' i ≫ ψU w) ∧
    (∀ w w' i, i ≤ B.b → ψU w ≫ ψM w' i = ψM w' i ≫ ψU w)
def LevelLoweringOfInclusion : Prop := LevIncl → FinCc → UCommP → LevDownM2
end ArtinGalois.Fam
