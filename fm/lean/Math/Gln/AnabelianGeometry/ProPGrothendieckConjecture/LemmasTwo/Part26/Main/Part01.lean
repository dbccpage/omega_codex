import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Main.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Assembly.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part05

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Top
theorem main_lemma21 : ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar.NewOrdinaryPart := ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar.op_head
theorem main_lemma19 : ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar.LogarithmicFormsIndependent := ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar.logarithmicFormsIndependent_of main_lemma16 main_lemma9
theorem main_lemma88 : ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames.O2 := ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames.o2_of main_lemma24 main_lemma26 main_lemma16 main_lemma9 main_lemma29 main_lemma36 main_lemma27 main_lemma19 main_lemma20
theorem main_lemma89 : ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames.O3 := ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames.o3_of main_lemma104 main_lemma81 main_lemma95 main_lemma91 main_lemma24 main_lemma26 main_lemma16 main_lemma28 main_lemma25 main_lemma27 main_lemma21 main_lemma88
theorem main_lemma96 : ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames.TowersOfRatios := ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames.tw_of main_lemma104 main_lemma95 r_b_st main_lemma75 main_lemma84
theorem r_g_tw : ProPGrothendieck.MotivicMarkedExtensions.T1.G.CellTowerStatement := ProPGrothendieck.MotivicMarkedExtensions.T1.G.tw_of main_lemma69 main_lemma107 main_lemma106
theorem main_lemma6 : ProPGrothendieck.MotivicMarkedExtensions.T1.B.LF := ProPGrothendieck.MotivicMarkedExtensions.T1.B.lf_of r_b_st main_lemma49
theorem r_b_br2 : ProPGrothendieck.MotivicMarkedExtensions.T1.B.BR2 := ProPGrothendieck.MotivicMarkedExtensions.T1.B.t1_br2 r_b_st main_lemma49 r_b_lt r_b_b1 r_b_b3 main_lemma6 r_l_d1 main_lemma52
theorem r_o0 : ProPGrothendieck.MotivicMarkedExtensions.T1.O0 := r_o0_c main_lemma89 main_lemma96 r_g_tw main_lemma6
theorem t0_head : ProPGrothendieck.MotivicMarkedExtensions.T1.T0 ∧ ProPGrothendieck.MotivicMarkedExtensions.T1.CurveGroupIsMotivic ∧ ProPGrothendieck.MotivicMarkedExtensions.T1.TM := ⟨r_t0_c main_lemma89 main_lemma96 r_g_tw main_lemma6, main_lemma71, main_lemma70⟩
theorem main_lemma108 : ProPGrothendieck.MotivicMarkedExtensions.T1.TA := main_lemma68 main_lemma89 main_lemma96 r_g_tw r_b_br2
end ProPGrothendieck.MotivicMarkedExtensions.T1.Top
