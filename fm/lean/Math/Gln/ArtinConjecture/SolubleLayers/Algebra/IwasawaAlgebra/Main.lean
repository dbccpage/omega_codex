import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.DivisionWithRemainder
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

namespace ArtinSoluble.Iwasawa

variable {p : ℕ} {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]

instance instIsIntegrallyClosed [IsFiniteZpModule p G] [IsMulTorsionFree G] [PComplete p A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] : IsIntegrallyClosed (Iwasawa A G) := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  exact .of_equiv (coords A e).symm.toRingEquiv

end ArtinSoluble.Iwasawa
