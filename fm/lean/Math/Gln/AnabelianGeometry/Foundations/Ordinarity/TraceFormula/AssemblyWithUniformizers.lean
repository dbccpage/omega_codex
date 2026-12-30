import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Assembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {q : ℕ}

theorem eigenclassTraceFormula_of_charSum (hCart : CartierFacts.{u} q) (hRR : RiemannRochForForms.{u} q) (hFin : FrobeniusPowFixedPlacesFinite.{u} q)
    (hDeg1 : PlacesDegreeOne.{u} q) (hConst : UnitFunctionIsConstant.{u} q) (hPD : PrincipalDivisorDegreeZero₅.{u} q)
    (hMove : MovingLemma.{u} q) (hPiEx : AutActsOnForms.{u} q) (hDat : FrobeniusDatumExistsOfPrincipalDegree.{u} q)
    (hPsW : TwistedCartierPoleBound.{u} q) (hLin : TwistedCartierLinear.{u} q) (hSurj : TwistedActionSurjective.{u} q) (hClassStatement₃ : CartierInjectiveClassInvariant.{u} q)
    (hDim : FormSectionsDimNonprincipal.{u} q) (hMonodromySquareDet : DetEqCharCoef.{u} q) (hPiInvC : CharSumFrobeniusInvPow.{u} q)
    (hGFin : FrobeniusFixedClassesFinite.{u} q) (hcCoef : CharSumEqEffectiveDivisorSum.{u} q) (hcMq : CharSumNsmulCharEqPow.{u} q)
    (hcMneg : CharSumNegEqUnitMul.{u} q) : EigenclassTraceFormula.{u} q :=
  cartierTrace_of_stages hCart hRR hFin hDeg1 hConst hPD hMove hPiEx
    (fun k F _ _ _ _ _ hq hk hF g hg hg2 hgq m => hDat k F hq hk hF g hg hg2 hgq m hPD)
    hPsW hLin hSurj hClassStatement₃ hDim hMonodromySquareDet
    (fun k F _ _ _ _ _ hq hk hF g hg hg2 hgq m => hPiInvC k F hq hk hF g hg hg2 hgq m hPD)
    hGFin hcCoef hcMq hcMneg

end O
end PadicSections
