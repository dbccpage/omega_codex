import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part17

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
theorem f2p_holds : F2p := t1h_f2p_of f1_holds
theorem aux_statement_of_inertiaFieldSmooth (sm : InertiaFieldSmooth) : TowersLiveOnInertia :=
  have h2 := t1h_h2 t1h_h1
  have nx := zeroFreeDiscConjugatesMissPoint_of_discPointValues t1h_h1 h2 t1h_h3 t1h_h4 (g6_of t1h_h1 h2 t1h_h3) g7_holds (radiiStatement_of_first_hypothesis t1h_h1) pole_removal_holds sm discPointValues_holds (measureValuedCocycles_of t1h_h1)
  towersLiveOnInertia_of_ramificationSpreads (hh_of_h4_ny_sm_f1_f2p t1h_h4 (of_nx nx) sm f1_holds f2p_holds) (unramifiedTowersVanish_of_lemmas t1h_h4 nx sm f1_holds t1h_g5 (dp_of f1_holds))
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
