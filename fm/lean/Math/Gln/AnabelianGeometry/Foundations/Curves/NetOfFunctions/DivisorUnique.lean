import Gln.AnabelianGeometry.Foundations.Curves.Nets.DivisorUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Discreteness

namespace PadicSections
namespace G

open PadicSections.B

theorem divisorUniqueAlgClosed_holds (k F : Type) [Field k] [Field F] [Algebra k F] :
    DivisorUniqueAlgClosed k F := by
  intro hF hk f D D' hD hD'
  have := hk
  have hU := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ (k := k) (F := F) hF).1
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht ((hD V t ht).symm.trans (hD' V t ht))

end G
end PadicSections
