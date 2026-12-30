import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part02

namespace ProPGrothendieck.CurveTowers.T.K
theorem lu_holds₂ : SmoothLayersFormModPower := smoothLayersFormModPower_of_smooth_layer sl_of
theorem inertiaConsequence_xa : XA' := xaN_of lu_holds₂
theorem inertiaConsequence_gm : GM' := gmN_of inertiaConsequence_xa (g2_of' lu_holds₂ mp_of (formDivisionLemma_of_smoothLayers lu_holds₂))
theorem inertiaConsequence_m2 : M2' := m2p_of lu_holds₂ mp_of
theorem rm_holds₂ : SmallSizesGiveTotalInertia := smallSizesGiveTotalInertia_of lu_holds₂
theorem xt_holds₂ : TowerTracesLemma := towerTracesLemma_of lu_holds₂
end ProPGrothendieck.CurveTowers.T.K
