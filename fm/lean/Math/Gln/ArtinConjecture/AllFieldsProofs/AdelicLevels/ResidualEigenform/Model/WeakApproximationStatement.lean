import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.EigenformStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

def WaP : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (p : ℕ) [Fact p.Prime],
  1 ≤ n → (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w) →
  ∀ (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (V : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))), V ∈ nhds 1 →
    ∃ (γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (h h' : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), h ∈ V ∧
      (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w h'.1 = 1) ∧ g = rationalUnitaryInclusion γ * h * h'

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
