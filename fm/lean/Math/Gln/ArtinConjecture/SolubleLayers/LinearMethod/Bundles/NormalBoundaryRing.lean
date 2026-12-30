import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Normality
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.PrincipalRing
namespace ArtinSoluble.L.LagrangianBundles

variable {p d : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]

instance normal (X : R.SliceRing p d) (E : Edge p G) : IsIntegrallyClosed (E.𝔸 X.Λ) := E.isIntegrallyClosed X.Λ

end ArtinSoluble.L.LagrangianBundles
