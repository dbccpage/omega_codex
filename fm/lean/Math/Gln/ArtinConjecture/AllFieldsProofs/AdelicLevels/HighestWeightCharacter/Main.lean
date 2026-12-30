import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.Congruence
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.Norm
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.RationalValues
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

theorem chi_facts (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k))
    (H : HighestWeightCharacterHypotheses k n p ι κ l W₀ P) :
    C1 k n unr so p ι l P ∧ C2 k n unr so p ι κ l W₀ P ∧ C3 k n unr so p ι l W₀ P :=
  ⟨c1_holds k n unr so p ι κ l W₀ P H, c2_holds k n unr so p ι κ l W₀ P H, c3_holds k n unr so p ι κ l W₀ P H⟩

end ThetaMeasures.CharacterCongruences
