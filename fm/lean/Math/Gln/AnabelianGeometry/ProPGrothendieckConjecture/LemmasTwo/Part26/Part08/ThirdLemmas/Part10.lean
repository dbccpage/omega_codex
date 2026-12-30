import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part06

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
theorem s2_holds : S2 := s2_of t1h_h4 CurvesPositiveChar.d0_holds Z.towerLayersStatement_holds s1_of
theorem s3_holds : S3 := s3_of (unramified_layer_simple_root t1h_h4) D.sl_holds
theorem inertiaFieldSmooth_holds : InertiaFieldSmooth := inertiaFieldSmooth_of_clause t1h_h4 (s3_join s2_holds s3_holds)
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
