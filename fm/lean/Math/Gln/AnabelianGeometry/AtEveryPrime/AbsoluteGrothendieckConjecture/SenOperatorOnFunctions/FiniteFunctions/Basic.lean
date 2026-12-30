import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_senDerivMatrix_of_datum_atEveryPrime (hp : 2 ≤ p) {X I : Type} [Fintype I] [DecidableEq I] {a : padicInertiaSubgroup p → X → X}
    {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T) {H : Subgroup (padicInertiaSubgroup p)}
    {ν : X → I → ℤ_[p]} {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hD : Dat p a H ν B) :
    ∃ Θ, isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ ∧
      ∀ d, T (co p d ν) = co p (fun i' => ∑ i, d i * Θ i i') ν := by
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p I H B hp hD.1 hD.2.1
  exact ⟨Θ, hΘ, hT I H ν B Θ hD hΘ⟩

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
