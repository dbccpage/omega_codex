import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.Uniqueness
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.Limit
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.InductiveStep
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.InflationRestriction
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.OverFiniteFieldClosure
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Powers

namespace PadicSections
namespace G

theorem pshConjugate_all {A P : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group P] (F : PshFilt A) (hc : PshConv F) (N : Subgroup P) (ph : P) (R : Set (P →* A))
    (rho rho' : P →* A) (D : PshData F N ph R rho') (hr : rho ∈ R)
    (h1 : ∀ x, rho' x * (rho x)⁻¹ ∈ F.K 1) :
    ∃ ka ∈ F.K 1, ∀ x, pshConj ka rho x = rho' x :=
  pshConjugate pshLim_holds pshStep_holds pshInfRes_holds F hc N ph R rho rho' D hr h1

theorem torsionTrivialAut_of_finiteOrder_of_primeOrder (hF : AutFiniteOrderOverFpBar) (hP : PrimeOrderTorsionTrivialAutOverFpBar) : TorsionTrivialAutOverFpBar :=
  torsionTrivialAut_of_finite_of_prime_of_pow hF hP powTrivialOnPrimaryTorsion_holds

end G
end PadicSections
