import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ConnectionBound

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology 
noncomputable section

theorem m0_main_of_Nu (p : ℕ) [Fact p.Prime] (hNu : CoordinateNormProperties p) : LevelZeroModuleExists₂ p := fun _ Z =>
  ⟨m0_W Z, m0_conn Z, fun a ψ => ⟨m0_In_iff Z a ψ, m0_link Z a ψ⟩, m0_bound Z hNu⟩

theorem m0_main (p : ℕ) [Fact p.Prime] (hNu : CoordinateNormProperties p) (_hInd : IndependenceStatement p) : LevelZeroModuleExists₂ p := m0_main_of_Nu p hNu

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
