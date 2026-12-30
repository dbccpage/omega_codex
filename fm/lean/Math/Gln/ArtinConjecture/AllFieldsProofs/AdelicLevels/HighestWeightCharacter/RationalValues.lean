import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CharacterRationality.Main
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

theorem c3_holds (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k))
    (H : HighestWeightCharacterHypotheses k n p ι κ l W₀ P) : C3 k n unr so p ι l W₀ P := by
  intro w hw₀ hw b _
  refine ArtinAllFieldsProofs.TriangularCharValues.chi_mem ι _ l H.half w (H.half.sub hw₀) hw b (fun i => ((κ : ℤ) - 1) * ((n : ℤ) - i.val))
    fun σ hσ i => ?_
  exact H.wt_W _ i (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.over_of ι W₀ σ (hσ.symm ▸ hw₀))

end ThetaMeasures.CharacterCongruences
