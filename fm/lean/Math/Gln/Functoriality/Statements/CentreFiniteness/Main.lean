import Gln.Functoriality.Statements.CentreFiniteness.Assembly
import Gln.Functoriality.Statements.CentreFiniteness.Places
import Gln.Functoriality.Statements.CentreFiniteness.LieDerivativeCoordinates
import Gln.Functoriality.Statements.CentreFiniteness.FiltrationSymbols
import Gln.Functoriality.Statements.CentreFiniteness.InvariantPolynomials
import Gln.Functoriality.Statements.CentreFiniteness.LieDerivativeCommutator
import Gln.Functoriality.Statements.CentreFiniteness.CapelliSymbols
import Gln.Functoriality.Statements.CentreFiniteness.ProductSymbols
import Gln.Functoriality.Statements.CentreFiniteness.RealFormZariskiDensity
import Gln.Functoriality.Statements.CentreFiniteness.SymmetricInvariants
open AutomorphicRepComparison.Z in
theorem AutomorphicRepComparison.centreCheck : AutomorphicRepresentation.CentreCheck :=
  zM (zA (z1 rF z1a) (z2 rF) z3a z3c) zE z3b (zL1 zL0) (zL2 zL0) (placeCentreFiniteness_holds zL0)
