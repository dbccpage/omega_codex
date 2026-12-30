import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  MvPowerSeries Matrix Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspPropertiesAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c, AtCusp p ρ (x c) → ∀ V : Subgroup F, IsOpen (V : Set F) → V.Normal →
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h10 : H1 ≤ H0) (ρ1 : H1 →* MulAut V) (g' m : ℕ) (α' β' : Fin g' → V)
      (y : Fin (m + 1) → V), (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) ∧
      MarkedGaloisHypothesesAtEveryPrime p H1 V ρ1 α' β' y ∧ OnlyWeightsZeroOne p ρ1 ∧ AtCusp p ρ1 (y (Fin.last m)) ∧
      ∀ q : F, ∃ (f : H1 → V) (c' : Fin (m + 1)) (v : V), Coc p ρ1 f ∧ TwistActsByCharacterPower p ρ1 f (v * y c' * v⁻¹) ∧
        Near p H1 fun σ => (f σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q

end

end AbsoluteGrothendieck.IwasawaAlgebraModules
