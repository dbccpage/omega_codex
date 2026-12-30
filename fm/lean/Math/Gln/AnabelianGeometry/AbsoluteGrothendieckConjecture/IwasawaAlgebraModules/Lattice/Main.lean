import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Lattice.FromDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.PowerSeriesDivision.Main

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
variable (p : ℕ) [Fact p.Prime]

theorem lat_main : LatticeCoordinatesExist p :=
  lat_main_of p (AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesDivision₂.div_main p)

end AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
