import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ConnectionEquivariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.FractionField

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) (σ : Z.Y.Γ)

theorem m0_τK_φ_atEveryPrime (f : PS m Z.G.CC) : Z.τK σ (m0_φ_atEveryPrime Z 0 f) = m0_φ_atEveryPrime Z 0 (m0_τ_atEveryPrime Z σ f) := by
  rw [m0_φ_zero_atEveryPrime, m0_φ_zero_atEveryPrime, Z.fieldAction_embedding, m0_τ_apply_atEveryPrime]

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
