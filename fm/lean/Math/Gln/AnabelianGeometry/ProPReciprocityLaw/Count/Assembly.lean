import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.ProductsExist
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count

theorem localMapsAreGlobal_of_periods {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (hp : p ≠ 2)
    (algebraic : AlgebraicPeriods ι) (transcendental : TranscendentalPeriods ι)
    (independent : IndependentOfPrime) : LocalMapsAreGlobal ι :=
  localMapsAreGlobal_of hp Family.Varieties.tateFacts (Family.Varieties.productsExist _) algebraic
    transcendental independent (denseOfConstant Family.Varieties.tateFacts)
    (denseOfLarge Family.Varieties.tateFacts) edgesAreIndependent linksGiveRelations
    filtrationsAreProper conjugatesAreLocal

end MainClauses.AnabelianReciprocity.ProP.Count
