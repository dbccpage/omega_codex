import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.ConjugateEmbedding
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [Fact p.Prime]

def cj (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] : k →+* k := ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelComplexConjRingHom k

def sg (n : ℕ) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (P : Finset (Pl k)) (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) : k →+* AutomorphyLiftingStatement.Ql p :=
  if DefiniteUnitaryGroup.placeOfEmbedding₄ (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) ∈ P then ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)
  else (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)).comp (cj k)

def glAt (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (σ : k →+* AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (AutomorphyLiftingStatement.Ql p) :=
  if hw : DefiniteUnitaryGroup.placeOfEmbedding₄ σ ∉ Z.SB then ((Z.gl hw (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) g.1)).val).map (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelCompletionExtension σ) else 1

def chi (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (P : Finset (Pl k))
    (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : AutomorphyLiftingStatement.Ql p :=
  ∏ j, ∏ i, (glAt Z (sg n ι P j) g i i) ^ (l.a (ι.toRingHom.comp (sg n ι P j)) i)

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
