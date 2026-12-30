import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.TheoremOfTheSquare

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

theorem s5_of : ThetaFunctionFirstStatement → ThetaProductStatement → QuadraticProductRelation → C0 → S5 := fun hN hP hQz hC0 =>
  prod_sections_of_theoremOfSquare (theoremOfSquare_of hQz hC0) hN hP

end PadicSections.G.ZarhinThetaJacobians
