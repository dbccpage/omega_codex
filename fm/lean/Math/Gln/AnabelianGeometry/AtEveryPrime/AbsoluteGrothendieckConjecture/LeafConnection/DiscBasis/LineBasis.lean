import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.LineBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.AlmostInvariantQuotients

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable (Z : LeafData₂AtEveryPrime p m)

theorem levelExponent_map_add_atEveryPrime : ∀ i a b, lev Z.j Z.β i (a + b) = lev Z.j Z.β i a + lev Z.j Z.β i b :=
  beta_add_of_lin _ fun i => ((lev_lin_atEveryPrime Z).2 i).2

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
