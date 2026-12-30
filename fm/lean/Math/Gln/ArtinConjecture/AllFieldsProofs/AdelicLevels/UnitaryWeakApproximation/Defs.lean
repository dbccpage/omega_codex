import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.UnitaryWeakApproximationAtP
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

def NbhdContainsPadicBall : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (p : ℕ) [Fact p.Prime],
  ∀ V : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), V ∈ nhds 1 →
    ∃ U : ∀ w : Pl k, Set (LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)ˣ, (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → U w ∈ nhds 1) ∧
      ∀ x : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w x.1 = 1) →
        (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w x.1 ∈ U w) → x ∈ V

def AdelicSplittingAtP : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (p : ℕ) [Fact p.Prime],
  ∀ x : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), ∃ a b : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), x = a * b ∧
    (∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w a.1 = 1) ∧
    (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w a.1 = prW w x.1) ∧
    (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w b.1 = 1)

def RationalPointsDenseAtP : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (p : ℕ) [Fact p.Prime],
  1 ≤ n → (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w) →
  ∀ (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (U : ∀ w : Pl k, Set (LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)ˣ),
    (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → U w ∈ nhds 1) →
    ∃ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w ((rationalUnitaryInclusion γ)⁻¹ * g).1 ∈ U w

end ThetaMeasures.UnitaryWeakApproximationAtP
