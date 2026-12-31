import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismIdempotent.SemisimpleIdempotent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismIdempotent.RangeEndomorphism

noncomputable section

namespace PadicSections.G.Mv

theorem endomorphismIdempotentProperty_of_baseChange (hZKa : PadicSections.G.ZarhinThetaJacobians.ZKa) (hSm : PadicSections.G.ZarhinThetaJacobians.AdjointMatrixSpanSemisimple) (hBc : JacobianBaseChange₂) (hAlgebraicBaseChangeProperty : AlgebraicBaseChangeProperty) : EndomorphismIdempotentProperty :=
  PadicSections.G.Statements₃.endomorphismIdempotent_of_clauses PadicSections.G.SemisimpleIdempotent.i1 (PadicSections.G.RangeEndomorphism.i2 hZKa hBc hAlgebraicBaseChangeProperty) hSm

end PadicSections.G.Mv
