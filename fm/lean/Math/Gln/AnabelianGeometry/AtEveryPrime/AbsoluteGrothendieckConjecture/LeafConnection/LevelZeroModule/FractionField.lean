import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.FractionField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Defs

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) (a : Fin m → ℕ∞)

def m0_φ_atEveryPrime : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC := ik.comp (specializeRingHom a)

theorem m0_φ_apply_atEveryPrime (f : PS m Z.G.CC) : m0_φ_atEveryPrime Z a f = ik (sp a f) := congrArg ik (specializeRingHom_apply a f)

theorem m0_φ_zero_atEveryPrime (f : PS m Z.G.CC) : m0_φ_atEveryPrime Z 0 f = ik f := by rw [m0_φ_apply_atEveryPrime, specialize_zero]

theorem m0_φq_ne_atEveryPrime : m0_φ_atEveryPrime Z a Z.q ≠ 0 := by rw [m0_φ_apply_atEveryPrime]; exact toFraction_ne_zero (m0_q_ne_atEveryPrime Z a)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
