import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.PlaceBasics
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.FunctionFieldImperfect
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.GenusMinusOneFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.FormZerosFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.RemovingPointsFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.AssemblyFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CommutingPowerCharTorsion

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

structure EigenclassExistenceHypothesesFbar (q : ℕ) : Prop where
  base : CurveBasicProperties.{0}
  rr : RiemannRochAlgClosed.{0}
  deg1 : PlacesHaveDegreeOne.{0}
  riemannRochCanonical₃ : RiemannRochCanonicalFiniteClosure
  div : Pic0DivisibleCharZeroOrAlgOverFinite
  fin : PicTorsionFiniteCharZeroOrAlgOverFinite
  torsQ : Pic0CharTorsionFiniteAlgebraic
  lg : ∀ q' : ℕ, LangSemilinearFixedSpan.{0} q'
  frobeniusFixedClassesFinite₂ : FrobeniusFixedClassesFinite.{0} q
  well : PairingCharBimultiplicative.{0} q
  ker : PairingCharKernel.{0} q
  be : PairingCharSemilinearTrivial.{0} q
  cCoef : CharSumEqEffectiveDivisorSum.{0} q

theorem eigenclassExistence_of_hypothesesFbar {q : ℕ} (h : EigenclassExistenceHypothesesFbar q) : EigenclassExistence.{0} q := by
  have hPts : CoprimePeriodPlacesExist.{0} := TExPts_of h.base h.rr (semilinearFixedVectorsSpan_of_lang h.lg)
  have hHK : NonprincipalSpecialityIndexFbar := nonprincipalSpecialityIndexFbar_of_riemannRochCanonical h.base h.riemannRochCanonical₃
  have hRR1 : RiemannRochGenusSubOneFbar := riemannRochGenusSubOneFbar_of_riemannRochCanonical h.base h.riemannRochCanonical₃
  have hBase : DifferentialBasePointsFiniteFbar := differentialBasePointsFiniteFbar_of_zerosFinite (differentialZerosFiniteFbar_of_riemannRochCanonical h.base h.riemannRochCanonical₃)
  have hMove : EffectiveDivisorPointRemoval.{0} := effectiveDivisorPointRemoval_of_riemannRochFbar (placeDegreeEqOne_of_degreeOne h.deg1) hPts hHK hBase hRR1
  have hFib : DifferenceClassFibresFinite.{0} :=
    TExFib_of (placeHasUniformizer_of_base h.base) (placeResidueFieldConstant_of_base h.base) (functionZerosFinite_of_base h.base) (functionFieldImperfect_of_base h.base)
  exact eigenclassExistence_of_pairingChar_properties_finiteField (frobeniusPowCommutesFixesTorsion_of_torsionFiniteAlgebraic q h.fin h.torsQ)
    (TEx3Geo_of q hPts hFib hMove torsionFixedOfCoprimePowFixed_holds₂ h.frobeniusFixedClassesFinite₂ (placeHasUniformizer_of_base h.base))
    TExSum_holds (TExBetaCl_holds q) h.div h.fin h.frobeniusFixedClassesFinite₂ fixedPointsCoprimePartOrder_holds₂ h.well h.ker h.be h.cCoef

end O
end PadicSections
