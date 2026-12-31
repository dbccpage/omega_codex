import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessCharZeroFiniteField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Main

noncomputable section

namespace PadicSections.G.WeilPairingPerfect₃

theorem pairingPerfectCharZeroOrFinite_holds : PadicSections.V.PairingPerfectCharZeroOrAlgOverFinite :=
  PadicSections.V.CPPerfG_main PadicSections.V.CBaseT_base PadicSections.K.ClPerf_main PadicSections.K.ClTorDivP_main PadicSections.K.moving_lemma_curve
    PadicSections.K.ClPair_main PadicSections.K.ClLev_main

end PadicSections.G.WeilPairingPerfect₃
