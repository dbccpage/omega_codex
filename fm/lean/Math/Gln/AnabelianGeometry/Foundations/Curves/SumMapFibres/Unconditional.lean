import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.Main
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sumMapFibres_of_premises (hFr2 : AlgebraicBaseChangeAuxiliaryC) (hDe : DerivationStatement) : E6 := e6_of infiniteFibreProperty_holds hFr2 hDe

end PadicSections.G.Mv
