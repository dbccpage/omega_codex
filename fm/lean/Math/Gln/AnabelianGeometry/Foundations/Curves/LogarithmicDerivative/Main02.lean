import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Rationality
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.RationalityReduction
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.FormExistence
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.DivisorOfPower
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Frobenius
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.MittagLefflerDescent
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part04
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.CoefficientLinearMap
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part06
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.LinearProjection
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part07
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Duality

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem dlog_rational_of_cartier (hCd : CurveDerivationStatementB) (hAu0 : CurveAutomorphismProperties) (hSrP : SrP) (hRs : ResidueStatement) (hVx : LocalEquationAuxiliaryA) (hFt : FiniteDimensionalCharPStatement) (hDS : LinearDescentOfScalar)
    (hPv : PlaceDivisorSecondStatement) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hLD : PlaceDivisorFirstStatement) (hAv : PlaceDivisorSixthStatement) : CurveAutomorphismStatement :=
  dlog_rational_of_dlogOfEquationDefinedOver hCd (dlogDefinedOver_glue hAu0 (logDeriv_form_exists_of_premises hDS hPv hDe2) (residueMemFieldOfDefinition_of_cartier hPv hCa0 hDe2)
    baseConstantsLeField_holds (divisorOfProductPower_q1 hAu0 hDe2)
    (fixedFormsDualClasses_of_mittagLeffler (cartierFixedBasis_of_cartier hFt hLD hCa0 hAu0 hDe2) (complementBasis_of_automorphism hAu0 hDe2)
      (classesWithPrescribedPairing_of_residue hAv hCa0 hDe2 hRs) mittagLefflerDescent_holds hRs hCa0 hAu0)
    (logDeriv_frobenius_of_premises hCa0 hDe2 hRs hVx hPv) (logDeriv_descent_of_mittagLefflerDescent hSrP hRs mittagLefflerDescent_holds memBaseOfMemAllSpecializations_holds))

end PadicSections.G.Mv
