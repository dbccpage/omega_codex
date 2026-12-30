import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.OperatorHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
namespace ArtinGalois.Fam
def LowDegreeCohomologyOfComparison : Prop := CmpIn → CountIn → SpecializedCohomologyLowDegrees
def CmpInN : Prop := OpsIn → GalStabIn → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → CmpIn
def CountInN : Prop := OpsIn → GalStabIn → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D) →
  (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine →
  ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) → StrongMultiplicityOneHypothesis → CountIn
def FiniteLevelComplexOfGaloisStable : Prop := OpsIn → GalStabIn → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → InterpolatingComplexFiniteLevel
def DirectSummandOfGaloisStable : Prop := OpsIn → GalStabIn → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LevelZeroDirectSummand
def FormDim : Prop := ∀ (B : Base) (D : Datum B), D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ),
  IsForm n χ φ → ArtinGalois.Aut.Sph φ → ∃ d, 0 < d ∧ IsLevelFixedDimension φ d
def RankBoundOfSummandAndFormDim : Prop := LevelZeroDirectSummand → SpecializedCohomologyLowDegrees → FormDim → EigensystemBoundsFinite
section sin
open CategoryTheory
def OpenFin : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 →
  OpenId 𝔞 ∧ Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
def UOperatorUniformizerChange : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ),
  OpHyp D c W0 n 𝔞 cc → ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ D.P w → ∀ π π' ψ ψ',
  IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ →
  IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π' (normalizedActionOnCoefficients D c W0 n 𝔞 w π') ψ' →
  ∃ s : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ, cochainMapOfHom D ψ' = (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D ψ
def RnComm : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ),
  OpHyp D c W0 n 𝔞 cc → ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → ∀ ψ ψ',
  ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
    ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ) →
  ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ') ∨
    ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ') →
  ∀ q, HomologicalComplex.homologyMap (cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ') q =
    HomologicalComplex.homologyMap (cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ) q
def RkBd : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (C : Cx D c (RamifiedHeckeFunction D c W0)), C.Spec2 W0 → ∃ R : ℕ → ℕ, ∀ n i, C.rk n i ≤ R i
def SpecIndepN2 : Prop := OpsIn → (∀ B : Base, DescendedLatticeFreeSpanning (B := B)) → IwasawaCompleteForOpenIdeals → OpenFin → GalStabIn → UOperatorUniformizerChange → RnComm → RkBd →
  SpecIndepS
end sin
end ArtinGalois.Fam
