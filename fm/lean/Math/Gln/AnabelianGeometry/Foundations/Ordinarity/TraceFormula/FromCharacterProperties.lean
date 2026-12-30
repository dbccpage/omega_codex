import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.AssemblyWithUniformizers
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Assembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.CartierCeiling
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.ClassInvariance
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.CoefficientEquality
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.DataExistence
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.Determinant
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.Dimension
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.EvaluationMultiplicative
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.SectionOperators
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.Linearity
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.Recurrence
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.NewtonIdentities
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.FrobeniusCartier
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.FrobeniusOnForms
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.FrobeniusOnSections
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.FrobeniusInverseCharacter
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.FrobeniusInverse
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PowerDivisor
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PowerOperator
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PowerFrobenius
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PowerValues
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.CartierIterate
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PushforwardPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.Restriction
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.RestrictionTrace
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.Surjectivity
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.TraceVanishing
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.TraceFirstPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.TracePowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.TraceStability
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.TraceLinearity
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.TraceUnit
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.ValueNonzero
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.NonPrincipalVanishing

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem eigenclassTraceFormula_of_characterProperties (q : ℕ) (hCart : CartierFacts.{u} q) (hRR : RiemannRochForForms.{u} q) (hFin : FrobeniusPowFixedPlacesFinite.{u} q)
    (hDeg1 : PlacesDegreeOne.{u} q) (hConst : UnitFunctionIsConstant.{u} q) (hPD : PrincipalDivisorDegreeZero₅.{u} q)
    (hMove : MovingLemma.{u} q) (hNull : RegularFunctionsNullstellensatz.{u} q) (hSep : RegularFunctionsSeparatePlaces₂.{u} q)
    (hDivEx : PadicSections.Z.ExistsPrincipalDivisor.{u} q) (hGF : FrobeniusFixedClassesFinite.{u} q) (hcC : CharSumEqEffectiveDivisorSum.{u} q)
    (hMq : CharSumNsmulCharEqPow.{u} q) (hMn : CharSumNegEqUnitMul.{u} q) : EigenclassTraceFormula.{u} q := by
  have hDim : FormSectionsDimNonprincipal.{u} q := fun k F _ _ _ _ _ hq hk hF g hg hg2 hgq m =>
    differentialSpaceDimOfHasDiv_holds q k F hq hk hF g hg hg2 hgq m hDivEx
  have hW1 : SimplePoleSectionsSum.{u} q := simplePoleSectionsSum_holds q
  have hTUnit : FrobeniusDifferencesUnitIdeal.{u} q := frobeniusDifferencesUnitIdeal_holds q
  have hTrOneB := traceFormulaFirstPowerOfStages_holds q hCart hRR hDeg1 hPD hNull hSep (differentialSpace_operations_hold q) (twistedCartierLinear_holds q)
    (twistedCartierPoleBound_holds q) (twistedTraceStableOfHyp_holds q) (twistedTraceInvariantOfHyp_holds q) (twistedTraceLinearOfHyp_holds q) hTUnit (twistedCartierResidue_holds q) hW1
    traceOfLineQuotient_holds
  have hTrPowB := traceFormulaPowersOfStages_holds q hCart hFin hPD (exists_autActionOnForms q) (aut_commutes_cartier q) hTrOneB
    (twistedCartierLinear_holds q) (twistedCartierPoleBound_holds q) (formActionPow_holds q) (placeActionPow_holds q) (twistedCartierPowOfComm_holds q)
    (powFunctionDivisor_holds q) (iteratedValueEqOrbitSumValue_holds q)
  have hyp129 := determinantEqCharSumOfStages_holds q hCart hRR hFin hDeg1 hConst hPD newtonIdentitiesDet_holds eulerProductRecursion_holds hTrPowB
    hDim (charSumEqDivisorValueSum_holds q) (divisorEvalMul_holds q) (placeValueNeZeroOffDivisor_holds q)
  exact eigenclassTraceFormula_of_charSum hCart hRR hFin hDeg1 hConst hPD hMove (exists_autActionOnForms q) (frobeniusDatumExistsOfPrincipalDegree_holds q)
    (twistedCartierPoleBound_holds q) (twistedCartierLinear_holds q) (twistedActionSurjective_holds q) (cartierInjectiveClassInvariant_holds q) hDim hyp129
    (charSumFrobeniusInvPow_holds q) hGF hcC hMq hMn

end O
end PadicSections
