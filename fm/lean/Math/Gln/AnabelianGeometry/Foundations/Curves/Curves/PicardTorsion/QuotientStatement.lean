import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessCharZeroFiniteField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.FixedTateModule

namespace PadicSections
namespace K

theorem ClOrdOne_of (hFb : PicZeroDivisibleFiniteFieldClosure) (q : ℕ) (hR : PadicSections.V.RiemannRochCanonicalFiniteClosure) (hH : PadicSections.V.HolomorphicFormsDimFiniteClosure₂) :
    PadicSections.O.OrdinaryCoverSingleForm.{0} q := by
  have hB := PadicSections.V.CBaseT_base
  have hMove := PadicSections.V.CPMove_main hB riemannRoch_algClosed
  exact PadicSections.O.OrdOne_finalC q ⟨ClPair_main, weil_reciprocity_algClosed, picDivisible_of_divisible_finiteFieldClosure hFb,
    PadicSections.V.CPPerfG_main hB ClPerf_main (picDivisible_of_divisible_finiteFieldClosure hFb) hMove ClPair_main ClLev_main,
    ClTorC_fin, hR, hH⟩

theorem ClYFixQ_of (hFb : PicZeroDivisibleFiniteFieldClosure) (hC : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite) : PadicSections.H.TateModuleFixedPartQuotient :=
  PadicSections.H.tateModuleFixedPartQuotient_of_torsionCard (picDivisible_of_divisible_finiteFieldClosure hFb) hC

end K
end PadicSections
