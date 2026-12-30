import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.LocalDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterNorm.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.CharacterCongruences
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinAllFieldsProofs.ResidualEigenfunction
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem c2_holds (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k))
    (H : HighestWeightCharacterHypotheses k n p ι κ l W₀ P) : C2 k n unr so p ι κ l W₀ P := by
  exact ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong.c2 k n unr so p ι κ l W₀ P H ArtinAllFieldsProofs.EligibleFormCount.Count.splitPlaceDecomposition_holds

end ThetaMeasures.CharacterCongruences
