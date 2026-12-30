import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def OpenGroupStatementAtEveryPrime : Prop := openGroupSplittingAtEveryPrime

def LinkStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) → ∀ V W : Subgroup F, IsOpen (V : Set F) →
    ∀ (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q →
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab → actionPreservesSubgroup p ρ act.G W →
    ∃ (D : F → Fin (R + m) → padicIntMvPowerSeries p h)
      (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)),
      IsFoxDerivationMatrix p ρ V W act ab b q D U ∧ galoisOpenActionCocycleData p h (R + m) act act.G U

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup
