import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.GaugeStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements


namespace AbsoluteGrothendieck.TruncatedMagnusSeries
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def EigenvectorLinearPartsSpanAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup F))
      (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
      (∀ Θ0, Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0 → KK p Θ0 = ⊤) ∧
      ∀ f c' (v : F), Coc p ρ f → TwistActsByCharacterPower p ρ f (v * x c' * v⁻¹) → Tr p ρ μ ⊤ f 1

end

end AbsoluteGrothendieck.TruncatedMagnusSeries
