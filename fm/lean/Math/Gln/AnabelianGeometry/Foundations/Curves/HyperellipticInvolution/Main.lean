import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusTwo
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.Centrality
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.GenusComparison

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem curveModelFirstProperty_of_castelnuovo (hNI : NIc) (hLv0 : TowerLevelProperty) (hPh : TowerPairFirstStep) (hPuP : PuP) (hHw : FunctionFieldRiemannHurwitz)
    (hM : CastelnuovoDegreeLemmas.MCa) : CurveModelFirstProperty :=
  NonHyperellipticAssembly.glue hNI genusComparison_holds hLv0 hPh hPuP (CentralHyperellipticInvolution.involutionExistsPrime_of_castelnuovo hPuP hM) GenusExistsTwo.genusTwoDegreeTwoPencil_holds
    (GenusAscent.hGenUp hHw GenusExistsTwo.genEx) GenusExistsTwo.genEx

end PadicSections.G.Mv
