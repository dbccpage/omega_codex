import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonHyperelliptic.GenusAtLeastThree
import Gln.AnabelianGeometry.Foundations.Curves.NonHyperelliptic.Part01

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem nHz_of (hLg : CurveDerivationStatementA) (hRs : ResidueStatement) (hMk : AlgebraicBaseChangeAuxiliaryB) : NHz :=
  nonHyperelliptic_of_genus_of_degreeTwo (nonHyperellipticGenusPart_of_residue hLg hRs) (nonHyperellipticDegreeTwoPart_of_morphism hMk)

end PadicSections.G.Mv
