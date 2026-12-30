import Gln.AnabelianGeometry.RiemannExistence.Statement
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Converse.Properness

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

theorem converse : RiemannExistenceConverse := by
  intro A _ _ _ B _ _ _ _ hE hF
  haveI := hE
  haveI := hF
  exact ⟨isCoveringMap_pts_res, fun x => (finite_fibre_pts_res x).to_subtype⟩

end NonPolarizableAndCovers

end
