import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FoxSplittingSublattice : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    ∃ x w i0, Split p (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) x w ∧ x i0 = 0 ∧
      dd (fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd (fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) (w i) = 0

def FoxSplittingSublatticeOfInputs : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → SenCommutesTwistedEquivariantMap p → FoxSplittingSublattice p

end
end AbsoluteGrothendieck.W72.Fox
