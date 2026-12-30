import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart10.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart10.Assembly

namespace ProPGrothendieck.MonodromyTensorLemmas
theorem monodromy_lemma5 (un : V.UnionsOfCurves) (id : V.CoefficientExtensionByZero) (f1 : ProPGrothendieck.FW.F1) (f2 : ProPGrothendieck.FW.F2) : ProPGrothendieck.MonodromyTensorLemmas.LayerEulerProductIdentity ∧ ProPGrothendieck.MonodromyTensorLemmas.GeneralTraceTheorem ∧ ProPGrothendieck.MonodromyTensorLemmas.EulerProductWidestForm :=
  have h := V.monodromyVanishing_curveLemmasImplication (fun p _ _ => ⟨ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L.FA_of_F1_F2 f1 f2 p, V.auxiliary_prime_statement_holds p, V.rc_holds p⟩) (V.auxiliary_property_of un) (V.deckGroupTraceStatement_of_nodalCurveReduction (V.nodalCurveReduction_of_unionsOfCurves un id)) V.auxiliaryStatement_holds₂ (V.metabelianQuotients_of₄ V.rationalRelationsAndProjectors_holds) V.fourthTraceAuxiliaryStatement_holds E.monodromyConditionNecessary_holds monodromy_lemma1
  ⟨h.1, h.2, X.eulerProductWidestForm_of_generalTraceTheorem (fun _ a c => X.levelsAreCurvesNearOne_of_padicSubfieldFreeCriterion a c ProPGrothendieck.MotivicMarkedExtensions.T1.K.filledLayersClosedSurfaces_holds) ProPGrothendieck.MotivicMarkedExtensions.T1.K.surface_group_is_curve_group h.1 h.2⟩
end ProPGrothendieck.MonodromyTensorLemmas
