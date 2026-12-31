import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.ManyFixedPlacesIdentity
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.InvariantPlaceSetFiniteField

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem finite_aut_of_torsion_places_algebraic (q : ℕ) (hB : CurveBasicProperties.{0}) (hRR : RiemannRochAlgClosed.{0}) (hT : DegreeZeroDivisorTorsion.{0} q)
    (hTF : FiniteTorsionPlacesAlgebraic) : LinearAutFiniteOfGenusGeTwo.{0} q :=
  linearAutFinite_of_fixedPlacesBound_of_invariantPlaceSet q (autFixedPlacesBound_of_degPrin hB (principalDegreeZeroOfBaseFacts_holds hB hRR))
    (autInvariantPlaceSet_of_finiteTorsionPlacesAlgebraic q hB (autInvariantCanonicalClass_of_riemannRoch hB hRR) hT hTF)

end O
end PadicSections
