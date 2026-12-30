import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.SplittingReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SenOperatorCompatibility

namespace AbsoluteGrothendieck.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72.Fox
noncomputable section

theorem split_main (p : ℕ) [Fact p.Prime] : FoxSplittingSublatticeOfInputs p := by
  intro hEx hFun hO hC hEq
  refine split_of hEx hC fun X M M' z π hle hπ Ψ hΨ => ?_
  have hp : 3 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : p ≠ 2 := X.hyp.1.1
    omega
  obtain ⟨act, c, up, U, hP, hFx, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  obtain rfl : Ψ = Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r) := Matrix.ext hΨ
  exact foxColumns_intertwine_senOperator hp hEq hO M M' z π hle hπ
    (hFun _ z.G.io _ z.β z.G.io_norm (hC X M z).2.2.1).2.2.2.2.2.2.2.2.1 hP hFx hB hc hP' hFx' hB'
end
end AbsoluteGrothendieck.W72.Th
