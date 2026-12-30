import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.CuspLemmaReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusStableLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.VanishingAndLifting
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Vanishing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FromClosedness

namespace PadicSections
namespace G

theorem cusp_first_half_of_unramified_chars (hFin : UnramifiedCharsFinite₂) (hEig : UnramifiedEigencharBound) (hCj : FrobeniusConjHomeomorph)
    (hLift : UnramifiedCharLifting₂) : FrobeniusEigenKilledByUnramified :=
  cusp_first_half_of_annihilated_of_lifting (eigenelement_annihilated_of_finite_of_bound hFin hEig hCj) hLift

theorem cusp_second_half_of_inertia_union_closed (hCpt : InertiaUnionOutsideClosed) : CuspidalOfKilledByUnramified := cusp_second_half_of_inertia_closed hCpt

theorem cusp_corollary_of_unramified_chars (hFin : UnramifiedCharsFinite₂) (hEig : UnramifiedEigencharBound)
    (hCj : FrobeniusConjHomeomorph) (hLift : UnramifiedCharLifting₂) (hCpt : InertiaUnionOutsideClosed) :
    FrobeniusEigenMemInertia :=
  cusp_corollary_of_halves frobenius_pow_stabilizes_layer (cusp_first_half_of_unramified_chars hFin hEig hCj hLift) (cusp_second_half_of_inertia_union_closed hCpt)

theorem cusp_lemma_of_unramified_chars (hFC : FrobeniusOnCanonicalGenerator) (hSep : InertiaGroupsSeparated) (hFin : UnramifiedCharsFinite₂)
    (hEig : UnramifiedEigencharBound) (hCj : FrobeniusConjHomeomorph) (hLift : UnramifiedCharLifting₂)
    (hCpt : InertiaUnionOutsideClosed) : MatchPreservesCuspInertia :=
  cusp_lemma_of_corollary hFC hSep (cusp_corollary_of_unramified_chars hFin hEig hCj hLift hCpt)

end G
end PadicSections
