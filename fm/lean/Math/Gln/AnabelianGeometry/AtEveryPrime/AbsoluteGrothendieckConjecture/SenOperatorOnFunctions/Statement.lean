import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def HodgeTateJetsOfOpenSubgroupAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
      (∀ j : ℕ, Spd p ρ {f | IsTwistedJetFunctional p V ψ j f}) ∧
      ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (f : F → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → f ≠ 0 →
        IsTwistedJetFunctional p V ψ 1 f → HasCyclotomicWeightOn p ρ H k f → k = 0 ∨ k = 1

end

end AbsoluteGrothendieck.SenOperatorOnFunctions
