import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.LatticeGluing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.StableLattice

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nn_N : LineLatticeStatement p := nn_glue p (nn_free p) (nn_lat p)

theorem nn_main (_h1 : LineCoordinatesExist p) (_h2 : IndependenceStatement p) (_h3 : CoordinateNormProperties p) : LineLatticeStatement p := nn_N p

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
