import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part04

namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
theorem FA_of_F1_F2 (f1 : FW.F1) (f2 : FW.F2) (p : ℕ) [Fact p.Prime] : AbsoluteGenusZero.SemisimpleAndTateProperty p := FreeCase.free_case_of_class_complements_commutants (FreeCase.curveClassComplementsCommutants_of_pushforwards model_aux_statement_holds₂ f1 f2)
theorem allPrimes_all (a : FW.All) (p : ℕ) [Fact p.Prime] : AbsoluteGenusZero.SemisimpleAndTateProperty p := FA_of_F1_F2 a.1 a.2.1 p
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
