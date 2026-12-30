import Gln.AlgebraicGeometry.BlowUps.BoundaryLocus
import Gln.AlgebraicGeometry.BlowUps.StandardCharts
import Gln.AlgebraicGeometry.BlowUps.Generators
import Gln.AlgebraicGeometry.BlowUps.RatioCharts
import Gln.AlgebraicGeometry.BlowUps.ProjectivityCriterion

universe u

namespace BlowUps

theorem bp : BlowUpPreservesProjective.{u} := blowUpPreservesProjective_of_charts blowup out gen up in_

theorem chow : FlatteningTheory.HeadChowNoeth.{u} := FlatteningTheory.Chow.headNoeth

end BlowUps
