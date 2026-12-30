import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterDefs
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

structure HighestWeightCharacterHypotheses (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ)
    (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k)) : Prop where
  one_le : 1 ≤ n
  p_dvd : p - 1 ∣ 2 * n
  p_lt : p < 2 * n + 1
  κ_pos : 0 < κ
  κ_dvd : 2 * (p ^ 2 - 1) ∣ κ
  over_p : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w ∧ (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ 2 ∧ ∃ ζ : Fv k w, IsPrimitiveRoot ζ p
  wt_cong : ∀ τ j, ((p : ℤ) ^ 2 - 1) ∣ l.a τ j + ((n : ℤ) - j.val)
  wt_W : ∀ τ j, LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val)
  W_p : ∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal ∧ cP w ∉ W₀
  half : IsHalf p W₀ P

def C1 (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (P : Finset (Pl k)) : Prop :=
  ∀ g, Up (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) P g → IsIntegralAboveP₂ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p g →
    ‖ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P g - 1‖ < 1

def C2 (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k)) : Prop :=
  ∀ w ∈ W₀, ∀ (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (b : GLv (Fin (2 * n + 1)) w), b.val.BlockTriangular id →
    ‖ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw b)‖ =
      ∏ j : Fin (2 * n + 1), ‖b.val j j‖ ^ (((κ : ℤ) - 1) * ((n : ℤ) - j.val))

def C3 (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k)) : Prop :=
  ∀ w ∈ W₀, ∀ (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (b : GLv (Fin (2 * n + 1)) w), b.val.BlockTriangular id →
    ∃ c : ℚ_[p], ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw b) =
      algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) c

end ThetaMeasures.CharacterCongruences
